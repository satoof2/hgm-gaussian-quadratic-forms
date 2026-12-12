module
public import HGM.T5.Bernstein
import all HGM.T5.Bernstein
public import Mathlib.Analysis.Complex.Basic

public section
noncomputable section
open WeylAlgebra
namespace HGM.T5.SourceGrowth

variable {σ : Type} {R M : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M]
  [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]

private theorem lower (a b : R) (m : M) (c lam : ℂ)
    (h : a * b = b * a + c • (1 : R)) (hm : a • b • m = lam • m) (k : ℕ) :
    ∃ z : ℂ, a • (b ^ (k+1)) • m = z • (b ^ k) • m := by
  induction k with
  | zero => exact ⟨lam, by simpa using hm⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+c, ?_⟩
    rw [pow_succ' b (k+1), mul_smul, ← mul_smul a b, h, add_smul, mul_smul, hz,
      smul_assoc, one_smul, add_smul, smul_comm b z, ← mul_smul b, ← pow_succ']

def axis (x d : σ → R) (i : σ) (b : Bool) := if b then d i else x i

variable {x d : σ → R} (h : IsWeylPair x d)
include h

omit [Algebra ℂ R] in
private theorem cross {i j : σ} (hne : i ≠ j) (a b : Bool) :
    Commute (axis x d i a) (axis x d j b) := by
  cases a <;> cases b
  · exact h.commute_x i j
  · exact (h.commute_d_x_of_ne (Ne.symm hne)).symm
  · exact h.commute_d_x_of_ne hne
  · exact h.commute_d i j

private theorem single (i : σ) (a b : Bool) (r : ℕ) (m : M)
    (hm : (x i * d i) • m = 0) :
    ∃ (e : Bool) (s : ℕ) (z : ℂ), s ≤ r+1 ∧
      axis x d i a • (axis x d i b ^ r) • m = z • (axis x d i e ^ s) • m := by
  by_cases he : a = b
  · subst b
    exact ⟨a,r+1,1,le_rfl,by rw [pow_succ', mul_smul, one_smul]⟩
  cases r with
  | zero => exact ⟨a,1,1,le_rfl,by simp⟩
  | succ r =>
    cases a <;> cases b <;> try contradiction
    · obtain ⟨z,hz⟩ := lower (x i) (d i) m (-1) 0
        (by simp [h.d_mul_x_self]) (by rw [← mul_smul, hm, zero_smul]) r
      exact ⟨true,r,z,by omega,hz⟩
    · obtain ⟨z,hz⟩ := lower (d i) (x i) m 1 1
        (by simp [h.d_mul_x_self]) (by rw [← mul_smul, h.d_mul_x_self, add_smul, hm,
          zero_add, one_smul, one_smul]) r
      exact ⟨false,r,z,by omega,hz⟩

omit h in
def word (x d : σ → R) (f : σ → Bool × ℕ) (l : List σ) :=
  (l.map fun i => axis x d i (f i).1 ^ (f i).2).prod

omit [Algebra ℂ R] in
private theorem away (i : σ) (a : Bool) (f : σ → Bool × ℕ) (l : List σ)
    (hi : i ∉ l) : Commute (axis x d i a) (word x d f l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact ((cross h hi.1 a (f j).1).pow_right _).mul_right (ih hi.2)

variable [DecidableEq σ]

private theorem act (i : σ) (a : Bool) (f : σ → Bool × ℕ) (l : List σ)
    (hl : l.Nodup) (hi : i ∈ l) (m : M) (hm : (x i * d i) • m = 0) :
    ∃ (e : Bool) (s : ℕ) (z : ℂ), s ≤ (f i).2+1 ∧
      axis x d i a • word x d f l • m =
        z • word x d (Function.update f i (e,s)) l • m := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl | hi
    · have hp : Commute (x i * d i) (word x d f l) :=
        (away h i false f l hj).mul_left (away h i true f l hj)
      obtain ⟨e,s,z,hs,hz⟩ := single h i a (f i).1 (f i).2 (word x d f l • m)
        (by rw [← mul_smul, hp.eq, mul_smul, hm, smul_zero])
      refine ⟨e,s,z,hs,?_⟩
      have ht : word x d (Function.update f i (e,s)) l = word x d f l := by
        unfold word
        congr 1
        apply List.map_congr_left
        intro j hj'
        rw [Function.update_of_ne (show j ≠ i from fun e => hj (e ▸ hj'))]
      simp only [word, List.map_cons, List.prod_cons, Function.update_self, mul_smul] at *
      rw [ht, hz]
    · obtain ⟨e,s,z,hs,hz⟩ := ih hl hi
      refine ⟨e,s,z,hs,?_⟩
      have hn : j ≠ i := fun he => hj (he.symm ▸ hi)
      have hc := (cross h hn.symm a (f j).1).pow_right (f j).2
      simp only [word, List.map_cons, List.prod_cons, Function.update_of_ne hn, mul_smul] at hz ⊢
      rw [← mul_smul, hc.eq, mul_smul, hz, smul_comm _ z]

omit h in
def box [Fintype σ] (x d : σ → R) (m : M) (k : ℕ) : Submodule ℂ M :=
  Submodule.span ℂ {v | ∃ f : σ → Bool × ℕ, (∀ i, (f i).2 ≤ k) ∧
    word x d f Finset.univ.toList • m = v}

variable [Fintype σ]

omit h [Algebra ℂ R] [IsScalarTower ℂ R M] [DecidableEq σ] in
theorem box_mono (x d : σ → R) (m : M) : Monotone (box x d m) := by
  intro k l hkl
  apply Submodule.span_mono
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f,fun j => (hf j).trans hkl,rfl⟩

theorem box_act (m : M) (hm : ∀ i, (x i * d i) • m = 0) (i : σ) (a : Bool)
    (k : ℕ) {v : M} (hv : v ∈ box x d m k) :
    axis x d i a • v ∈ box x d m (k+1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f,hf,rfl⟩ := hv
    obtain ⟨e,s,z,hs,hz⟩ := act h i a f Finset.univ.toList (Finset.nodup_toList _)
      (by simp) m (hm i)
    rw [hz]
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨_,?_,rfl⟩
    intro j
    by_cases hj : j = i
    · simpa [hj] using hs.trans (Nat.succ_le_succ (hf i))
    · rw [Function.update_of_ne hj]
      exact Nat.le_succ_of_le (hf j)
  | zero => simp
  | add u v _ _ hu hv => rw [smul_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [smul_comm]; exact Submodule.smul_mem _ c hv

omit h [Algebra ℂ R] [IsScalarTower ℂ R M] [DecidableEq σ] in
theorem box_bound (x d : σ → R) (m : M) (k : ℕ) (U : Submodule ℂ M)
    (hu : U ≤ box x d m k) :
    Module.finrank ℂ U ≤ (2 * (k+1)) ^ Fintype.card σ := by
  classical
  let b := fun f : σ → Bool × Fin (k+1) =>
    word x d (fun i => ((f i).1, (f i).2.val)) Finset.univ.toList • m
  have hb : box x d m k ≤ Submodule.span ℂ (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact Submodule.subset_span ⟨fun i => ((f i).1, ⟨_,Nat.lt_succ_of_le (hf i)⟩), rfl⟩
  have := Module.Finite.span_of_finite ℂ (Set.finite_range b)
  exact (Submodule.finrank_mono (hu.trans hb)).trans
    ((finrank_range_le_card (R := ℂ) b).trans (by simp))

omit h

abbrev Idx (n : ℕ) := Bool ⊕ Fin n
abbrev A (n : ℕ) := WeylAlgebra ℂ (Idx n)
abbrev Forms (n : ℕ) := Bool → Fin n → Fin n → ℂ
variable {n : ℕ} (B : Forms n)
def Symmetric : Prop := ∀ a i j, B a i j = B a j i

def q (a : Bool) : A n :=
  ∑ i, ∑ j, B a i j • (X ℂ (.inr i) * X ℂ (.inr j))

def correction (i : Fin n) : A n :=
  ∑ a, ∑ j, (2 * B a i j) • (X ℂ (.inr j) * D ℂ (.inl a))

def coord : Idx n → A n
  | .inl a => X ℂ (.inl a) - q B a
  | .inr i => X ℂ (.inr i)

def deriv : Idx n → A n
  | .inl a => D ℂ (.inl a)
  | .inr i => D ℂ (.inr i) + correction B i + X ℂ (.inr i)

def generator : Idx n → A n
  | .inl a => coord B (.inl a) * D ℂ (.inl a)
  | .inr i => deriv B (.inr i)

def source : Ideal (A n) := Ideal.span (Set.range (generator B))

private theorem bracket (u v w : A n) :
    ⁅u,v*w⁆ = ⁅u,v⁆ * w + v * ⁅u,w⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

private theorem xx (i j : Idx n) : ⁅X ℂ i, X ℂ j⁆ = 0 :=
  sub_eq_zero.mpr (X_mul_X i j)
private theorem dd (i j : Idx n) : ⁅D ℂ i, D ℂ j⁆ = 0 :=
  sub_eq_zero.mpr (D_mul_D i j)
private theorem dx (i j : Idx n) : ⁅D ℂ i, X ℂ j⁆ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j; simp [Ring.lie_def, D_mul_X_self]
  · simp [Ring.lie_def, D_mul_X_of_ne h, h]

private theorem xd (i j : Idx n) : ⁅X ℂ i, D ℂ j⁆ = - (if j = i then 1 else 0) := by
  rw [← dx, Ring.lie_def, Ring.lie_def, neg_sub]

private theorem brSum {ι : Type} [Fintype ι] (u : A n) (f : ι → A n) :
    ⁅u,∑ i, f i⁆ = ∑ i, ⁅u,f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
private theorem brSmul (u v : A n) (z : ℂ) : ⁅u,z • v⁆ = z • ⁅u,v⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
private theorem brLeft (u v w : A n) :
    ⁅u*v,w⁆ = u * ⁅v,w⁆ + ⁅u,w⁆ * v := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel
private theorem sumBr {ι : Type} [Fintype ι] (u : A n) (f : ι → A n) :
    ⁅∑ i, f i,u⁆ = ∑ i, ⁅f i,u⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
private theorem smulBr (u v : A n) (z : ℂ) : ⁅z • u,v⁆ = z • ⁅u,v⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

attribute [local simp] xx dd dx xd bracket brLeft brSum sumBr brSmul smulBr
  ite_mul mul_ite smul_ite Finset.sum_add_distrib smul_add

private theorem dq (hs : Symmetric B) (i : Fin n) (a : Bool) :
    ⁅D ℂ (Sum.inr i : Idx n), q B a⁆ =
      ∑ j, (2 * B a i j) • (X ℂ (.inr j) : A n) := by
  simp [q, two_mul, add_smul, hs a _ i]

@[local simp] private theorem plusBr (u v w : A n) : ⁅u+v,w⁆ = ⁅u,w⁆ + ⁅v,w⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel
@[local simp] private theorem brPlus (u v w : A n) : ⁅u,v+w⁆ = ⁅u,v⁆ + ⁅u,w⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel
@[local simp] private theorem subBr (u v w : A n) : ⁅u-v,w⁆ = ⁅u,w⁆ - ⁅v,w⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel
@[local simp] private theorem brSub (u v w : A n) : ⁅u,v-w⁆ = ⁅u,v⁆ - ⁅u,w⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel

def tangent (g : ℂ) : Idx n → A n
  | .inl a => D ℂ (.inl a)
  | .inr i => D ℂ (.inr i) + correction B i + g • X ℂ (.inr i)

set_option maxHeartbeats 1000000 in
theorem relations (hs : Symmetric B) (g : ℂ) : IsWeylPair (coord B) (tangent B g) := by
  have hdx (i j : Idx n) : ⁅tangent B g i,coord B j⁆ = if i = j then 1 else 0 := by
    cases i with
    | inl a => cases j <;> simp [tangent,coord,q]
    | inr i =>
      cases j with
      | inl a =>
        simp only [tangent,coord,plusBr,brSub,dq B hs]
        cases a <;> simp [correction,q]
      | inr j => simp [tangent,coord,correction]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    apply sub_eq_zero.mp
    rw [← Ring.lie_def]
    cases i <;> cases j <;> simp [coord,q]
  · intro i j
    apply sub_eq_zero.mp
    rw [← Ring.lie_def]
    cases i with
    | inl a => cases j <;> simp [tangent,correction]
    | inr i =>
      cases j with
      | inl a => simp [tangent,correction]
      | inr j =>
        simp [tangent,correction, hs true j i, hs false j i, eq_comm (a := j)]
        abel
  · intro i j hij
    exact sub_eq_zero.mp ((hdx i j).trans (ite_eq_right hij))
  · intro i
    have ht := hdx i i
    rw [ite_eq_left rfl, Ring.lie_def, sub_eq_iff_eq_add, add_comm] at ht
    exact ht

theorem pair (hs : Symmetric B) : IsWeylPair (coord B) (deriv B) := by
  have he : deriv B = tangent B 1 := by funext i; cases i <;> simp [deriv,tangent]
  rw [he]
  exact relations B hs 1

def changeMap (hs : Symmetric B) (g : ℂ) : A n →ₐ[ℂ] A n :=
  WeylAlgebra.lift ℂ ⟨(coord B,tangent B g),relations B hs g⟩

theorem neg_symm (hs : Symmetric B) : Symmetric (-B) :=
  fun a i j => congrArg Neg.neg (hs a i j)

theorem inverse (hs : Symmetric B) (g : ℂ) :
    (changeMap B hs g).comp (changeMap (-B) (neg_symm B hs) (-g)) = AlgHom.id ℂ (A n) := by
  apply WeylAlgebra.algHom_ext
  · intro i
    cases i <;> simp [changeMap,lift_X,coord,q,map_sum]
  · intro i
    cases i <;> simp [changeMap,lift_X,lift_D,tangent,coord,correction,map_sum]
    abel

def model : Idx n → A n
  | .inl a => X ℂ (.inl a) * D ℂ (.inl a)
  | .inr i => D ℂ (.inr i) + X ℂ (.inr i)

theorem correspondence (hs : Symmetric B) (i : Idx n) :
    changeMap B hs 0 (model i) = generator B i := by
  cases i <;> simp [changeMap,model,generator,lift_X,lift_D,tangent,deriv,coord]

abbrev Q := A n ⧸ source B
def cyclic : Q B := (source B).mkQ 1
def level (k : ℕ) := box (coord B) (deriv B) (cyclic B) k

theorem euler (i : Idx n) : (coord B i * deriv B i) • cyclic B = 0 := by
  have hz : generator B i • cyclic B = 0 := by
    unfold cyclic
    rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span ⟨i,rfl⟩
  cases i with
  | inl a => exact hz
  | inr i => rw [mul_smul]; change _ • (generator B (.inr i) • cyclic B) = 0
             rw [hz,smul_zero]

theorem adapted (hs : Symmetric B) :
    IsBernsteinFiltration ℂ (Idx n) (fun k => level B (2*k)) := by
  have mono : Monotone (level B) := box_mono _ _ _
  have hx (i : Idx n) (k : ℕ) {v : Q B} (hv : v ∈ level B k) :
      coord B i • v ∈ level B (k+1) := box_act (pair B hs) _ (euler B) i false k hv
  have hd (i : Idx n) (k : ℕ) {v : Q B} (hv : v ∈ level B k) :
      deriv B i • v ∈ level B (k+1) := box_act (pair B hs) _ (euler B) i true k hv
  refine IsBernsteinFiltration.of_generators (fun _ _ h => mono (Nat.mul_le_mul_left 2 h)) ?_ ?_
  · intro i k v hv
    have hl : level B (2*k+1) ≤ level B (2*(k+1)) := mono (by omega)
    cases i with
    | inr i => exact hl (hx (.inr i) _ hv)
    | inl a =>
      have ht : X ℂ (Sum.inl a : Idx n) = coord B (.inl a) + q B a := by simp [coord]
      rw [ht,add_smul]
      refine Submodule.add_mem _ (hl (hx _ _ hv)) ?_
      unfold q
      rw [Finset.sum_smul]
      apply Submodule.sum_mem
      intro i _
      rw [Finset.sum_smul]
      apply Submodule.sum_mem
      intro j _
      rw [smul_assoc,mul_smul,Nat.mul_succ]
      exact Submodule.smul_mem _ _ (hx (.inr i) _ (hx (.inr j) _ hv))
  · intro i k v hv
    have hl : level B (2*k+1) ≤ level B (2*(k+1)) := mono (by omega)
    cases i with
    | inl a => exact hl (hd (.inl a) _ hv)
    | inr i =>
      have ht : D ℂ (Sum.inr i : Idx n) =
          deriv B (.inr i) - coord B (.inr i) - correction B i := by simp [deriv,coord]
      rw [ht,sub_smul,sub_smul]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (hl (hd _ _ hv)) (hl (hx _ _ hv))) ?_
      unfold correction
      rw [Finset.sum_smul]
      apply Submodule.sum_mem
      intro a _
      rw [Finset.sum_smul]
      apply Submodule.sum_mem
      intro j _
      rw [smul_assoc,mul_smul (X ℂ _) (D ℂ _),Nat.mul_succ]
      exact Submodule.smul_mem _ _ (hx (.inr j) _ (hd (.inl a) _ hv))

theorem step_le (hs : Symmetric B) (k : ℕ) :
    Bernstein.step (source B) k ≤ level B (2*k) := by
  have hz : cyclic B ∈ level B (2*0) := by
    apply Submodule.subset_span
    refine ⟨fun _ => (false,0),fun _ => le_rfl,?_⟩
    simp [word]
  rintro _ ⟨p,hp,rfl⟩
  have ht := (adapted B hs).smul_mem hp hz
  change p • (source B).mkQ 1 ∈ level B (2*(k+0)) at ht
  rw [← map_smul, smul_eq_mul, mul_one] at ht
  exact ht

theorem bound (hs : Symmetric B) (k : ℕ) :
    Module.finrank ℂ (Bernstein.step (source B) k) ≤ 4^(n+2) * (k+1)^(n+2) := by
  apply (box_bound _ _ _ _ _ (step_le B hs k)).trans
  rw [← mul_pow, show Fintype.card (Idx n) = n+2 by simp [Idx,Nat.add_comm]]
  exact Nat.pow_le_pow_left (by omega) _

theorem standard (hs : Symmetric B) :
    IsHolonomicFiltration ℂ (Idx n) (Bernstein.step (source B)) := by
  apply Bernstein.holonomicFiltration
  rw [show Fintype.card (Idx n) = n+2 by simp [Idx,Nat.add_comm]]
  exact ⟨4^(n+2),0,fun k _ => bound B hs k⟩

theorem holonomic (hs : Symmetric B) : IsHolonomic ℂ (Idx n) (Q B) :=
  (isHolonomic_iff ℂ (Idx n) (Q B)).mpr ⟨_,standard B hs⟩

/-- Total degree before passing to the quotient. Applying this to the negative
forms gives the reverse substitution, with the same factor two. -/
theorem word_degree (hs : Symmetric B) (g : ℂ) (l : List (A n))
    (hl : ∀ p ∈ l, p ∈ generators ℂ (Idx n)) :
    changeMap B hs g l.prod ∈ bernsteinFiltration ℂ (Idx n) (2*l.length) := by
  have hx (i : Idx n) := X_mem_bernsteinFiltration_one (k := ℂ) i
  have hd (i : Idx n) := D_mem_bernsteinFiltration_one (k := ℂ) i
  have inc : bernsteinFiltration ℂ (Idx n) 1 ≤ bernsteinFiltration ℂ (Idx n) 2 :=
    bernsteinFiltration_mono (by decide)
  induction l with
  | nil => rw [List.prod_nil,map_one,List.length_nil,mul_zero]; exact SetLike.one_mem_graded _
  | cons p l ih =>
    have hp : changeMap B hs g p ∈ bernsteinFiltration ℂ (Idx n) 2 := by
      rcases hl p (by simp) with (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · rw [changeMap,lift_X]
        change coord B i ∈ _
        cases i with
        | inr i => exact inc (hx _)
        | inl a =>
          apply Submodule.sub_mem _ (inc (hx _))
          exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hx _) (hx _))
      · rw [changeMap,lift_D]
        change tangent B g i ∈ _
        cases i with
        | inl a => exact inc (hd _)
        | inr i =>
          refine Submodule.add_mem _ (Submodule.add_mem _ (inc (hd _)) ?_)
            (Submodule.smul_mem _ _ (inc (hx _)))
          exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hx _) (hd _))
    rw [List.prod_cons,map_mul,List.length_cons,Nat.mul_succ,add_comm]
    exact SetLike.mul_mem_graded hp (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))

end HGM.T5.SourceGrowth
