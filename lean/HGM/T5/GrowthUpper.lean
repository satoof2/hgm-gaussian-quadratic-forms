module
public import HGM.T5.PatchLower
public import HGM.T5.GlobalHolonomic
import all HGM.T5.Bernstein

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Integration OrderComparison WeylAlgebra Module
open scoped ENat
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

variable {σ : Type} {n : ℕ} {I : Ideal (WeylAlgebra ℂ σ)} {S : Set (Phase n)}
/-- A principal symbol relation restricted to the common zero set. It need
not be single-valued on operators outside this set. -/
structure SymbolLaw (I : Ideal (WeylAlgebra ℂ σ)) (S : Set (Phase n)) where
  R : ℕ → WeylAlgebra ℂ σ → (S → ℂ) → Prop
  scalar (c : ℂ) : R 0 (algebraMap ℂ _ c) (fun _ => c)
  add {k a b p q} : R k a p → R k b q → R k (a+b) (p+q)
  mul {k l a b p q} : R k a p → R l b q → R (k+l) (a*b) (p*q)
  up {k a p} : R k a p → R (k+1) a 0
  vanishes {k a p} : R k a p → a ∈ I → p = 0

namespace SymbolLaw
variable (r : SymbolLaw I S)
theorem smul {k a p} (h : r.R k a p) (c : ℂ) : r.R k (c • a) (c • p) := by
  have hh := r.mul (r.scalar c) h
  rw [zero_add,← Algebra.smul_def] at hh
  exact hh

theorem zero (k : ℕ) : r.R k 0 0 := by
  induction k with
  | zero => simpa using! r.scalar 0
  | succ k ih => exact r.up ih

/-- At fixed Bernstein budget m, record both the cyclic class and its order-k symbol. -/
def graph (m k : ℕ) : Submodule ℂ ((WeylAlgebra ℂ σ ⧸ I) × (S → ℂ)) where
  carrier := {x | ∃ a ∈ bernsteinFiltration ℂ σ m, I.mkQ a = x.1 ∧ r.R k a x.2}
  zero_mem' := ⟨0,zero_mem _,map_zero _,r.zero k⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx,hr⟩ ⟨b,hb,hy,hs⟩
    exact ⟨a+b,add_mem ha hb,by rw [map_add,hx,hy]; rfl,r.add hr hs⟩
  smul_mem' := by
    rintro c x ⟨a,ha,hx,hr⟩
    exact ⟨c • a,Submodule.smul_mem _ c ha,by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_smul,← Submodule.mkQ_apply,hx]; rfl,r.smul hr c⟩

def fst (m k : ℕ) : r.graph m k →ₗ[ℂ] Bernstein.step I m where
  toFun x := ⟨x.val.1,by obtain ⟨a,ha,he,_⟩ := x.property; exact ⟨a,ha,he⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def snd (m k : ℕ) : r.graph m k →ₗ[ℂ] (S → ℂ) :=
  (LinearMap.snd ℂ _ _).comp (r.graph m k).subtype

theorem inj (m k : ℕ) : Function.Injective (r.fst m k) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨x,p⟩,a,_,he,hr⟩ hx
  have h0 : x = 0 := congrArg Subtype.val hx
  have ha : a ∈ I := (Submodule.Quotient.mk_eq_zero I).mp (he.trans h0)
  exact Subtype.ext (Prod.ext h0 (r.vanishes hr ha))

def pool (m k : ℕ) := Submodule.span ℂ
  {p | ∃ i ≤ k, ∃ a ∈ bernsteinFiltration ℂ σ m, r.R i a p}

theorem mono {m k l j : ℕ} (hm : m ≤ l) (hk : k ≤ j) : r.pool m k ≤ r.pool l j := by
  apply Submodule.span_mono
  rintro p ⟨i,hi,a,ha,h⟩
  exact ⟨i,hi.trans hk,a,bernsteinFiltration_mono hm ha,h⟩

variable [Fintype σ]

theorem estimate (m k : ℕ) : Module.Finite ℂ (r.pool m k) ∧
    finrank ℂ (r.pool m k) ≤ finrank ℂ (r.graph m k) := by
  have := Bernstein.finite_step I m
  have hf (j) : Module.Finite ℂ (r.graph m j) := Module.Finite.of_injective _ (r.inj m j)
  have hr (i a p) (ha : a ∈ bernsteinFiltration ℂ σ m) (hp : r.R i a p) :
      p ∈ LinearMap.range (r.snd m i) := ⟨⟨(I.mkQ a,p),a,ha,rfl,hp⟩,rfl⟩
  induction k with
  | zero =>
    have hl : r.pool m 0 ≤ LinearMap.range (r.snd m 0) := by
      apply Submodule.span_le.mpr
      rintro p ⟨i,hi,a,ha,hp⟩
      exact hr _ a p ha (Nat.eq_zero_of_le_zero hi ▸ hp)
    exact ⟨Submodule.finiteDimensional_of_le hl,
      (Submodule.finrank_mono hl).trans (LinearMap.finrank_range_le _)⟩
  | succ k ih =>
    obtain ⟨hf',hb⟩ := ih
    let g := r.snd m (k+1)
    have hl : r.pool m (k+1) ≤ LinearMap.range g ⊔ r.pool m k := by
      apply Submodule.span_le.mpr
      rintro p ⟨i,hi,a,ha,hp⟩
      rcases hi.eq_or_lt with rfl | lt
      · exact (le_sup_left : LinearMap.range g ≤ _) (hr _ a p ha hp)
      · exact (le_sup_right : r.pool m k ≤ _) (Submodule.subset_span
          ⟨i,Nat.le_of_lt_succ lt,a,ha,hp⟩)
    let u : r.graph m k →ₗ[ℂ] LinearMap.ker g :=
      { toFun := fun x => ⟨⟨(x.val.1,0),by
          obtain ⟨a,ha,he,h⟩ := x.property
          exact ⟨a,ha,he,r.up h⟩⟩,rfl⟩
        map_add' := by intros; apply Subtype.ext; apply Subtype.ext; simp
        map_smul' := by intros; apply Subtype.ext; apply Subtype.ext; simp }
    have hu : Function.Injective u := fun x y he =>
      r.inj m k (Subtype.ext (congrArg (fun v : LinearMap.ker g => v.val.val.1) he))
    have hk := hb.trans (LinearMap.finrank_le_finrank_of_injective hu)
    refine ⟨Submodule.finiteDimensional_of_le hl,(Submodule.finrank_mono hl).trans ?_⟩
    have he := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range g) (r.pool m k)
    have hg := LinearMap.finrank_range_add_finrank_ker g
    omega

theorem bound (m : ℕ) : finrank ℂ (r.pool m m) ≤ finrank ℂ (Bernstein.step I m) := by
  have := Bernstein.finite_step I m
  exact (r.estimate m m).2.trans (LinearMap.finrank_le_finrank_of_injective (r.inj m m))

omit [Fintype σ] in
theorem times {a b : ℕ} {u v : S → ℂ} (hu : u ∈ r.pool a a) (hv : v ∈ r.pool b b) :
    u * v ∈ r.pool (a+b) (a+b) := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨i,hi,p,hp,hx⟩ := hx
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem y hy =>
      obtain ⟨j,hj,q,hq,hy⟩ := hy
      exact Submodule.subset_span ⟨i+j,add_le_add hi hj,p*q,
        SetLike.mul_mem_graded hp hq,r.mul hx hy⟩

omit [Fintype σ] in
theorem const_mem (c : ℂ) (m : ℕ) : (fun _ : S => c) ∈ r.pool m m := by
  apply r.mono (Nat.zero_le m) (Nat.zero_le m)
  refine Submodule.subset_span ⟨0,le_rfl,_,?_,r.scalar c⟩
  rw [bernsteinFiltration_zero,Submodule.mem_one]
  exact ⟨c,rfl⟩

omit [Fintype σ] in
theorem prod_mem {ι : Type} (s : Finset ι) (u : ι → S → ℂ) (m : ℕ)
    (h : ∀ i, u i ∈ r.pool m m) :
    (∏ i ∈ s, u i) ∈ r.pool (s.card*m) (s.card*m) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact r.const_mem 1 _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact r.times (h _) ih

/-- Every coordinate has an operator representative of some finite Bernstein degree. -/
def Generates : Prop := ∀ i : Vars n, ∃ a k, r.R k a (fun z => value z.val i)

omit [Fintype σ] in
theorem poly_mem (hg : r.Generates) (p : Poly n) :
    ∃ m, (fun z : S => eval z.val p) ∈ r.pool m m := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simpa [eval] using r.const_mem a 0⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,?_⟩
    simp only [map_add]
    exact add_mem
      (r.mono (le_max_left _ _) (le_max_left _ _) ha)
      (r.mono (le_max_right _ _) (le_max_right _ _) hb)
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨v,k,hv⟩ := hg i
    obtain ⟨b,hb⟩ := (Algebra.Filtration.isExhaustive_iff_forall_exists_mem
      (monotone_bernsteinFiltration (k := ℂ) (σ := σ))).mp inferInstance v
    have hh : (fun z : S => value z.val i) ∈ r.pool (max b k) (max b k) :=
      Submodule.subset_span ⟨k,le_max_right _ _,v,bernsteinFiltration_mono (le_max_left _ _) hb,hv⟩
    refine ⟨a+max b k,?_⟩
    simp only [map_mul,eval,MvPolynomial.aeval_X]
    exact r.times ha hh

/-- A surjective polynomial projection supplies an independent family by
interpolation on the t-by-...-by-t grid, at cost linear in t. -/
theorem grid (hg : r.Generates) {k : ℕ} (p : Fin k → Poly n)
    (hs : ∀ y : W k, ∃ z ∈ S, proj p z = y) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, t^k ≤ finrank ℂ (Bernstein.step I (t*L)) := by
  choose m hm using fun i => r.poly_mem hg (p i)
  let M := Finset.univ.sup m
  have hp (i) : (fun z : S => proj p z.val i) ∈ r.pool M M := by
    have h : m i ≤ M := Finset.le_sup (f := m) (Finset.mem_univ i)
    exact r.mono h h (hm i)
  refine ⟨k*M+1,by omega,fun t => ?_⟩
  let J := Fin k → Fin t
  let a (u : J) (i : Fin k) (j : Fin t) : S → ℂ :=
    if j = u i then 1 else fun z => proj p z.val i - (j.val : ℂ)
  let b (u : J) : S → ℂ := ∏ i, ∏ j, a u i j
  have hb (u : J) : b u ∈ r.pool (t*(k*M+1)) (t*(k*M+1)) := by
    have ha (i : Fin k) (j : Fin t) : a u i j ∈ r.pool M M := by
      unfold a
      split
      · exact r.const_mem 1 _
      · exact Submodule.sub_mem _ (hp i) (r.const_mem j.val _)
    have hh (i : Fin k) := r.prod_mem Finset.univ (a u i) M (ha i)
    have h := r.prod_mem Finset.univ (fun i => ∏ j, a u i j) _ hh
    simp only [Finset.card_univ,Fintype.card_fin] at h
    have he : k*(t*M) ≤ t*(k*M+1) := by
      rw [mul_left_comm k t M]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact r.mono he he h
  let v : J → r.pool (t*(k*M+1)) (t*(k*M+1)) := fun u => ⟨b u,hb u⟩
  have hi : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    obtain ⟨z,hz,he⟩ := hs (fun i => ((u i).val : ℂ))
    let x : S := ⟨z,hz⟩
    have hval (i : Fin k) : proj p x.val i = ((u i).val : ℂ) := congrFun he i
    have hu : b u x ≠ 0 := by
      simp only [b,Finset.prod_apply,Finset.prod_ne_zero_iff]
      intro i _ j _
      by_cases hj : j = u i
      · simp [a,hj]
      · simp [a,hj,hval,sub_ne_zero]
        exact fun e => hj (Fin.ext e.symm)
    have hv (w : J) (hw : w ≠ u) : b w x = 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
      simp only [b,Finset.prod_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ (u i))
      simp [a,Ne.symm hi,hval]
    have ht := congrArg (fun y : r.pool (t*(k*M+1)) (t*(k*M+1)) => y.val x) hc
    change (∑ i, c i • v i).val x = 0 at ht
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,v] at ht
    rw [Finset.sum_eq_single u (fun w _ hw => by rw [hv w hw,mul_zero])
      (by simp)] at ht
    exact (mul_eq_zero.mp ht).resolve_right hu
  have := (r.estimate (t*(k*M+1)) (t*(k*M+1))).1
  apply le_trans _ (r.bound _)
  simpa [J] using hi.fintype_card_le_finrank

theorem growth_upper (hg : r.Generates) (he : zeros eval (vanishing eval S) = S)
    {d : ℕ} (h : Bernstein.Growth I d) : Upper S d := by
  by_cases hn : vanishing eval S = ⊤
  · rw [← he,hn]
    rintro _ ⟨_,f,_,_,⟨x,hx⟩,hf⟩
    have h1 : eval (f x) 1 = 0 := (hf x hx).1 (show (1 : Poly n) ∈ (⊤ : Ideal _) by trivial)
    simp at h1
  obtain ⟨k,p,_,hk,hs,_⟩ := normalization (vanishing eval S) hn
  rw [he] at hs
  obtain ⟨L,hL,ht⟩ := r.grid hg p hs
  obtain ⟨C,k₀,hb⟩ := h
  have hkd : k ≤ d := by
    by_contra! hlt
    let t := C * (L+1)^d + k₀ + 1
    have hp : 0 < t := by unfold t; omega
    have ht0 : k₀ ≤ t * L := le_trans (by unfold t; omega : k₀ ≤ t) (Nat.le_mul_of_pos_right t hL)
    have ha : t^(d+1) ≤ t^k := Nat.pow_le_pow_right hp hlt
    have hu := (ha.trans (ht t)).trans (hb _ ht0)
    have hw : t*L+1 ≤ (L+1)*t := by nlinarith
    have hq := hu.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hw d))
    rw [pow_succ',mul_pow,← mul_assoc] at hq
    have : t ≤ C*(L+1)^d := Nat.le_of_mul_le_mul_right hq (pow_pos hp _)
    unfold t at this
    omega
  rw [upper_iff_dim eval (algebraic_matches he)]
  exact hk.trans (by exact_mod_cast hkd)

end SymbolLaw

def planeLaw (L : Ideal D2) : SymbolLaw (planeIdeal L) (char2 L) where
  R k a p := ∃ w q, read w = a ∧ Grade k w q ∧ ∀ z : char2 L, q z.val = p z
  scalar c := ⟨.const c,_,rfl,Grade.const c,fun _ => rfl⟩
  add := by
    rintro k _ _ _ _ ⟨w,_,rfl,hw,h1⟩ ⟨v,_,rfl,hv,h2⟩
    exact ⟨.add w v,_,rfl,hw.add hv,fun z => by simp [h1,h2]⟩
  mul := by
    rintro k l _ _ _ _ ⟨w,_,rfl,hw,h1⟩ ⟨v,_,rfl,hv,h2⟩
    exact ⟨.mul w v,_,rfl,hw.mul hv,fun z => by simp [h1,h2]⟩
  up := by
    rintro _ _ _ ⟨w,_,rfl,h,_⟩
    exact ⟨w,_,rfl,h.promote,fun _ => rfl⟩
  vanishes := by
    rintro k _ p ⟨w,q,rfl,h,hp⟩ ha
    have he : planeEquiv (read w) = w.op := Subtype.ext (read_act w)
    change planeEquiv (read w) ∈ L at ha
    rw [he] at ha
    exact funext fun z => (hp z).symm.trans (z.property w ha k q h)

theorem plane_gen (L : Ideal D2) : (planeLaw L).Generates := by
  rintro ⟨b,i|i⟩
  · cases b <;> cases i
    · exact ⟨read .x,0,.x,_,rfl,Grade.x,fun _ => rfl⟩
    · exact ⟨read .y,0,.y,_,rfl,Grade.y,fun _ => rfl⟩
    · exact ⟨read .dx,1,.dx,_,rfl,Grade.dx,fun _ => rfl⟩
    · exact ⟨read .dy,1,.dy,_,rfl,Grade.dy,fun _ => rfl⟩
  · exact Fin.elim0 i

theorem plane_upper (L : Ideal D2) {d : ℕ} (h : Bernstein.Growth (planeIdeal L) d) :
    Upper (char2 L) d :=
  (planeLaw L).growth_upper (plane_gen L) (plane_algebraic L) h

variable (B C : Form n)
def totalLaw (K : Ideal (Weyl B C)) : SymbolLaw (totalIdeal B C K) (characteristic B C K) where
  R k a p := ∃ q, Order B C k (totalEquiv B C a).val q ∧
    ∀ z : characteristic B C K, q z.val = p z
  scalar c := by
    rw [AlgEquiv.commutes]
    exact ⟨_,Order.scalar c,fun _ => rfl⟩
  add := by
    rintro k a b p q ⟨_,ha,h1⟩ ⟨_,hb,h2⟩
    rw [map_add]
    exact ⟨_,ha.add hb,fun z => by simp [h1,h2]⟩
  mul := by
    rintro k l a b p q ⟨_,ha,h1⟩ ⟨_,hb,h2⟩
    rw [map_mul]
    exact ⟨_,ha.mul hb,fun z => by simp [h1,h2]⟩
  up := by
    rintro _ _ _ ⟨_,h,_⟩
    exact ⟨_,h.up,fun _ => rfl⟩
  vanishes := by
    rintro k a p ⟨q,h,hp⟩ ha
    exact funext fun z => (hp z).symm.trans (z.property _ ha k q h)

def available (p : Sym n) : Prop := ∃ P, Order B C 0 P p

theorem available_sum {ι : Type} (s : Finset ι) (p : ι → Sym n)
    (h : ∀ i, available B C (p i)) :
    available B C (fun z => ∑ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨_,Order.scalar 0⟩
  | @insert i s hi ih =>
    obtain ⟨_,ha⟩ := h i
    obtain ⟨_,hb⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨_,ha.add hb⟩

theorem available_quad (R : Form n) : available B C (fun z => quad R z.1.2) := by
  apply available_sum B C Finset.univ
    (fun i z => ∑ j, coeff R i j * (z.1.2 i * z.1.2 j))
  intro i
  apply available_sum B C Finset.univ (fun j z => coeff R i j * (z.1.2 i * z.1.2 j))
  intro j
  exact ⟨_,(Order.scalar _).mul ((Order.w i).mul (Order.w j))⟩

theorem total_gen (K : Ideal (Weyl B C)) : (totalLaw B C K).Generates := by
  have aux {k P p} (h : Order B C k P p) :
      ∃ a l, (totalLaw B C K).R l a (fun z => p z.val) := by
    let w : Weyl B C := ⟨P,k,p,h⟩
    obtain ⟨a,ha⟩ := (totalEquiv B C).surjective w
    exact ⟨a,k,p,by rw [ha]; exact h,fun _ => rfl⟩
  rintro ⟨b,i|i⟩
  · cases b <;> cases i
    · obtain ⟨_,hq⟩ := available_quad B C B
      simpa only [Pi.add_apply,sub_add_cancel] using! aux ((Order.x).add hq)
    · obtain ⟨_,hq⟩ := available_quad B C C
      simpa only [Pi.add_apply,sub_add_cancel] using! aux ((Order.y).add hq)
    · exact aux Order.x'
    · exact aux Order.y'
  · cases b
    · exact aux (Order.w i)
    · exact aux (Order.w' i)

theorem total_upper (K : Ideal (Weyl B C)) {d : ℕ} (h : Bernstein.Growth (totalIdeal B C K) d) :
    Upper (characteristic B C K) d :=
  (totalLaw B C K).growth_upper (total_gen B C K) (total_algebraic B C K) h

theorem plane_of_growth (L : Ideal D2)
    (h : IsHolonomic ℂ Bool (IntegrationGrowth.P ℂ ⧸ planeIdeal L)) : Hol2 L := by
  have ht := (holonomic_iff _).mp h
  rw [Fintype.card_bool] at ht
  exact plane_upper L ht

theorem total_of_growth (K : Ideal (Weyl B C))
    (h : IsHolonomic ℂ (IntegrationGrowth.Idx n)
      (IntegrationGrowth.A ℂ n ⧸ totalIdeal B C K)) : Hol K := by
  have ht := (holonomic_iff _).mp h
  rw [show Fintype.card (IntegrationGrowth.Idx n) = n+2 by
    simp [IntegrationGrowth.Idx,Nat.add_comm]] at ht
  exact total_upper B C K ht

theorem integration_of_growth (K : Ideal (Weyl B C))
    (h : Bernstein.Growth (totalIdeal B C K) (n+2)) : Hol2 (J K) := by
  apply plane_of_growth
  rw [integration_ideal]
  apply IntegrationGrowth.integration
  apply (holonomic_iff _).mpr
  rwa [show Fintype.card (IntegrationGrowth.Idx n) = n+2 by
    simp [IntegrationGrowth.Idx,Nat.add_comm]]

/-- The only direction still needed for general Oaku is on the source. -/
theorem oaku_of_source_bound
    (h : ∀ K : Ideal (Weyl B C), Hol K → Bernstein.Growth (totalIdeal B C K) (n+2)) :
    Oaku B C := fun K hk => integration_of_growth B C K (h K hk)

theorem holDist_of_growth {T : T5.Dist GA.P}
    (h : GlobalHolonomic.Hol WeylAction.plane T) : HolDist T := by
  apply plane_of_growth
  have he : planeIdeal (Ann2 T) = WeylAction.ann WeylAction.plane T := by ext; rfl
  rwa [he]

open HGM.Normal
open scoped RealInnerProductSpace

/-- Original complex patch statement, without algebraic closure hypotheses. -/
theorem theorem5_one {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s)) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) := by
  obtain ⟨hf,h⟩ := GlobalHolonomic.theorem5_one s b
  refine ⟨holDist_of_growth hf,fun i => ?_⟩
  obtain ⟨hg,ht,hs,hm⟩ := h i
  exact ⟨holDist_of_growth hg,holDist_of_growth ht,holDist_of_growth hs,holDist_of_growth hm⟩

theorem corollary5 (hb : B.toLinearMap.IsSymmetric) (hc : C.toLinearMap.IsSymmetric)
    (pos : ∀ w ≠ 0, 0 < ⟪w,B w⟫) :
    HolDist (regular (complex_local (Push.local_cdf (GA.forms_smooth B C).continuous))) :=
  holDist_of_growth (GlobalHolonomic.corollary5 B C hb hc pos)

end HGM.T5.DimensionBridge
