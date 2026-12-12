module
public import HGM.T5.OneVariableImage
import all HGM.T5.OneVariableImage
public import PaperLib.RingTheory.WeylAlgebra.Simplicity

/-! Bernstein growth under integration along finitely many Weyl coordinates. -/
@[expose] public section
noncomputable section
namespace HGM.T5.IntegrationGrowth
open WeylAlgebra OneVariable Module

variable {K : Type} [Field K] {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]

section Inheritance
variable {σ : Type} [Fintype σ] [Module (WeylAlgebra K σ) M]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) N]

theorem of_injective (f : M →ₗ[WeylAlgebra K σ] N) (hi : Function.Injective f)
    (hN : IsHolonomic K σ N) : IsHolonomic K σ M := by
  obtain ⟨Γ,hΓ⟩ := (isHolonomic_iff K σ N).mp hN
  obtain ⟨h,ht,hf,C,k₀,hb⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  let g := f.restrictScalars K
  let F := fun k => (Γ k).comap g
  let l (k : ℕ) : F k →ₗ[K] Γ k := g.restrict (p := F k) (q := Γ k) (fun _ hx => hx)
  have inj (k) : Function.Injective (l k) :=
    fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  have fin (k) : Module.Finite K (F k) := by
    have := hf k
    exact Module.Finite.of_injective (l k) (inj k)
  refine (isHolonomic_iff K σ M).mpr ⟨F, (isHolonomicFiltration_iff K σ F).mpr
    ⟨?_, ?_, fin, C, k₀, ?_⟩⟩
  · rw [isBernsteinFiltration_iff]
    refine ⟨fun _ _ hle => Submodule.comap_mono (h.mono hle), ?_⟩
    intro p q a ha x hx
    change f (a • x) ∈ Γ (p+q)
    rw [map_smul]
    exact h.smul_mem ha hx
  · apply top_unique
    intro x _
    have hx : g x ∈ ⨆ k, Γ k := by rw [ht]; trivial
    obtain ⟨k,hk⟩ := (Submodule.mem_iSup_of_directed Γ h.mono.directed_le).mp hx
    exact Submodule.mem_iSup_of_mem k (show x ∈ F k from hk)
  · intro k hk
    have := hf k
    exact (LinearMap.finrank_le_finrank_of_injective (inj k)).trans (hb k hk)

theorem of_surjective (f : M →ₗ[WeylAlgebra K σ] N) (hs : Function.Surjective f)
    (hM : IsHolonomic K σ M) : IsHolonomic K σ N := by
  obtain ⟨Γ,hΓ⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨h,ht,hf,C,k₀,hb⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  let g := f.restrictScalars K
  refine (isHolonomic_iff K σ N).mpr ⟨fun k => (Γ k).map g,
    (isHolonomicFiltration_iff K σ _).mpr ⟨?_, ?_, ?_, C, k₀, ?_⟩⟩
  · rw [isBernsteinFiltration_iff]
    refine ⟨fun _ _ hle => Submodule.map_mono (h.mono hle), ?_⟩
    rintro p q a ha _ ⟨x,hx,rfl⟩
    exact ⟨a • x,h.smul_mem ha hx,map_smul f a x⟩
  · rw [← Submodule.map_iSup, ht, Submodule.map_top, LinearMap.range_eq_top]
    exact hs
  · intro k
    have := hf k
    exact Module.Finite.map _ _
  · intro k hk
    have := hf k
    exact (Submodule.finrank_map_le g (Γ k)).trans (hb k hk)

end Inheritance

abbrev Idx (n : ℕ) := Bool ⊕ Fin n
abbrev A (K : Type) [Field K] (n : ℕ) := WeylAlgebra K (Idx n)
abbrev P (K : Type) [Field K] := WeylAlgebra K Bool

variable {n : ℕ}
def up (K : Type) [Field K] (n : ℕ) : P K →ₐ[K] A K n :=
  inclusion K Function.Embedding.inl

theorem up_injective [CharZero K] : Function.Injective (up K n) :=
  WeylAlgebra.ringHom_injective_of_charZero K Bool (A K n) (up K n).toRingHom

def keep (n : ℕ) : Idx n ↪ Idx (n+1) :=
  (Function.Embedding.refl Bool).sumMap (Fin.succEmb n)

theorem skip (n : ℕ) (j : Idx n) : Sum.inr (0 : Fin (n+1)) ≠ keep n j := by
  cases j with
  | inl b => exact Sum.inr_ne_inl
  | inr j => exact fun h => Fin.succ_ne_zero j (Sum.inr.inj h.symm)

theorem up_succ (a : P K) : inclusion K (keep n) (up K n a) = up K (n+1) a := by
  induction a using WeylAlgebra.induction_on with
  | halg r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | hX j => unfold up inclusion; rw [lift_X, lift_X, lift_X]; rfl
  | hD j => unfold up inclusion; rw [lift_D, lift_D, lift_D]; rfl
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]

def dw (K : Type) [Field K] (i : Fin n) : A K n := D K (.inr i)

theorem dw_succ (j : Fin n) : inclusion K (keep n) (dw K j) = dw K j.succ := by
  unfold dw inclusion
  rw [lift_D]
  rfl

section Iteration
variable [Module (A K n) M] [IsScalarTower K (A K n) M]

/-- Sum of the images in the underlying vector space. -/
def total (K : Type) [Field K] {M : Type} [AddCommGroup M] [Module (A K n) M]
    (v : Fin n → M) : M := ∑ i, dw K i • v i

omit [IsScalarTower K (A K n) M] in
private theorem kernel_step [Module (A K (n+1)) N]
    (p : N →ₗ[K] M) (hp : Function.Surjective p)
    (hz : ∀ x, p x = 0 ↔ ∃ y, dw K (0 : Fin (n+1)) • y = x)
    (hd : ∀ j : Fin n, ∀ y, p (dw K j.succ • y) = dw K j • p y) (x : N) :
    (∃ v : Fin n → M, total K v = p x) ↔ ∃ v : Fin (n+1) → N, total K v = x := by
  have push (w : Fin n → N) :
      p (∑ j, dw K j.succ • w j) = total K (p ∘ w) := by
    simp only [map_sum, hd, total, Function.comp_apply]
  constructor
  · rintro ⟨v,hv⟩
    choose w hw using fun j => hp (v j)
    have eq : p ∘ w = v := funext hw
    obtain ⟨y,hy⟩ := (hz (x - ∑ j, dw K j.succ • w j)).mp (by
      rw [map_sub, push, eq, hv, sub_self])
    refine ⟨Fin.cons y w, ?_⟩
    unfold total
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hy, sub_add_cancel]
  · rintro ⟨v,rfl⟩
    refine ⟨p ∘ (fun j => v j.succ), ?_⟩
    rw [← push, total, Fin.sum_univ_succ, map_add,
      (hz _).mpr ⟨v 0,rfl⟩, zero_add]

/-- The composite projection is onto, intertwines the plane action and has
exactly the sum of derivative images as its kernel. -/
theorem iterated [CharZero K] (hM : IsHolonomic K (Idx n) M) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module K Q) (_ : Module (P K) Q)
      (_ : IsScalarTower K (P K) Q) (q : M →ₗ[K] Q),
      IsHolonomic K Bool Q ∧ Function.Surjective q ∧
      (∀ a x, q (up K n a • x) = a • q x) ∧
      (∀ x, q x = 0 ↔ ∃ v : Fin n → M, total K v = x) := by
  induction n generalizing M with
  | zero =>
    let e : Bool ↪ Idx 0 := Function.Embedding.inl
    let := restrictAction K M e
    have tower := restrictTower (K := K) (M := M) e
    refine ⟨M, inferInstance, inferInstance, inferInstance, tower, LinearMap.id,
      ?_, Function.surjective_id, fun _ _ => rfl, ?_⟩
    · obtain ⟨Γ,hΓ⟩ := (isHolonomic_iff K (Idx 0) M).mp hM
      obtain ⟨h,ht,hf,C,k₀,hb⟩ := (isHolonomicFiltration_iff K (Idx 0) Γ).mp hΓ
      have hh := image_filtration Γ (LinearMap.id (R := K) (M := M)) e h (fun _ _ => rfl)
      simp only [Submodule.map_id] at hh
      refine (isHolonomic_iff K Bool M).mpr ⟨Γ, (isHolonomicFiltration_iff K Bool Γ).mpr
        ⟨hh,ht,hf,C,k₀,?_⟩⟩
      simpa [Idx] using hb
    · intro x
      simp [total, eq_comm]
  | succ n ih =>
    let i : Idx (n+1) := .inr 0
    let := restrictAction K M (keep n)
    have tower := restrictTower (K := K) (M := M) (keep n)
    let U := derivativeImage (K := K) (M := M) i (keep n) (skip n)
    let p := U.mkQ.restrictScalars K
    obtain ⟨Γ,hΓ⟩ := (isHolonomic_iff K (Idx (n+1)) M).mp hM
    have hU : IsHolonomic K (Idx n) (M ⧸ U) :=
      (isHolonomic_iff K (Idx n) _).mpr ⟨_,eliminate i Γ (keep n) (skip n)
        (by simp [Idx, Nat.add_assoc]) hΓ⟩
    obtain ⟨Q,ag,km,pm,st,q,hQ,hs,he,hz⟩ := ih hU
    refine ⟨Q,ag,km,pm,st,q.comp p,hQ,hs.comp U.mkQ_surjective,?_,?_⟩
    · intro a x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← up_succ]
      exact (congrArg q (map_smul U.mkQ (up K n a) x)).trans (he a (p x))
    · intro x
      rw [LinearMap.comp_apply, hz]
      apply kernel_step p U.mkQ_surjective
      · intro y
        exact Submodule.Quotient.mk_eq_zero U
      · intro j y
        rw [← dw_succ]
        exact map_smul U.mkQ (dw K j) y

end Iteration

/-- The simultaneous sum is a vector subspace, not assumed stable under all X. -/
def derivatives (K : Type) [Field K] (n : ℕ) (M : Type) [AddCommGroup M]
    [Module K M] [Module (A K n) M] [IsScalarTower K (A K n) M] : Submodule K M where
  carrier := {x | ∃ v : Fin n → M, total K v = x}
  zero_mem' := ⟨fun _ => 0, by simp [total]⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun j => v j + w j, by simp [total, smul_add, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨v,rfl⟩
    refine ⟨fun j => c • v j, ?_⟩
    simp only [total, Finset.smul_sum, smul_comm (dw K _) c]

theorem quotient_equiv [Module (A K n) M] [IsScalarTower K (A K n) M]
    (q : M →ₗ[K] N) (hs : Function.Surjective q)
    (hz : ∀ x, q x = 0 ↔ ∃ v : Fin n → M, total K v = x) :
    ∃ e : (M ⧸ derivatives K n M) ≃ₗ[K] N, ∀ x, e (Submodule.Quotient.mk x) = q x := by
  have he : derivatives K n M = LinearMap.ker q :=
    Submodule.ext fun x => (hz x).symm
  refine ⟨(Submodule.quotEquivOfEq _ _ he).trans (q.quotKerEquivOfSurjective hs), ?_⟩
  intro x
  rfl

theorem commute_dw (a : P K) (i : Fin n) : Commute (dw K i) (up K n a) :=
  commute_inclusion (Sum.inr i : Idx n) (Function.Embedding.inl : Bool ↪ Idx n) (fun _ => Sum.inr_ne_inl) K a

/-- Formula (7) on the plane. Left multiplication is checked only for plane operators. -/
def J (I : Ideal (A K n)) : Ideal (P K) where
  carrier := {a | ∃ v : Fin n → A K n, up K n a - ∑ i, dw K i * v i ∈ I}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro a b ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨fun i => v i + w i, ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib, add_sub_add_comm]
    exact I.add_mem hv hw
  smul_mem' := by
    rintro a b ⟨v,hv⟩
    refine ⟨fun i => up K n a * v i, ?_⟩
    have eq : ∀ i, dw K i * (up K n a * v i) = up K n a * (dw K i * v i) := by
      intro i
      rw [← mul_assoc, (commute_dw a i).eq, mul_assoc]
    change up K n (a*b) - _ ∈ I
    simp only [map_mul, eq, ← Finset.mul_sum, ← mul_sub]
    exact I.mul_mem_left _ hv

theorem mem_J (I : Ideal (A K n)) (a : P K) :
    a ∈ J I ↔ ∃ p ∈ I, ∃ v : Fin n → A K n, up K n a = p + ∑ i, dw K i * v i := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,hv,v,(sub_add_cancel _ _).symm⟩
  · rintro ⟨p,hp,v,hv⟩
    exact ⟨v, by rw [hv, add_sub_cancel_right]; exact hp⟩

private theorem total_mkQ (I : Ideal (A K n)) (v : Fin n → A K n) :
    total K (I.mkQ ∘ v) = I.mkQ (∑ i, dw K i * v i) := by
  unfold total
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul I.mkQ (dw K i) (v i)).symm

theorem mem_J_iff (I : Ideal (A K n)) (a : P K) :
    a ∈ J I ↔ ∃ v : Fin n → (A K n ⧸ I), total K v = I.mkQ (up K n a) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨I.mkQ ∘ w, ?_⟩
    rw [total_mkQ]
    have he := (Submodule.Quotient.mk_eq_zero I).mpr hw
    rw [← Submodule.mkQ_apply, map_sub, sub_eq_zero] at he
    exact he.symm
  · rintro ⟨v,hv⟩
    choose w hw using fun i => I.mkQ_surjective (v i)
    rw [← show I.mkQ ∘ w = v from funext hw, total_mkQ] at hv
    refine ⟨w, (Submodule.Quotient.mk_eq_zero I).mp ?_⟩
    rw [← Submodule.mkQ_apply, map_sub, hv, sub_self]

variable [Module (P K) N] [IsScalarTower K (P K) N]

def orbit (x : N) : P K →ₗ[P K] N where
  toFun a := a • x
  map_add' a b := add_smul a b x
  map_smul' a b := mul_smul a b x

omit [IsScalarTower K (P K) N] in
theorem annihilator (I : Ideal (A K n)) (q : (A K n ⧸ I) →ₗ[K] N)
    (he : ∀ a x, q (up K n a • x) = a • q x)
    (hz : ∀ x, q x = 0 ↔ ∃ v : Fin n → (A K n ⧸ I), total K v = x) :
    LinearMap.ker (orbit (K := K) (q (I.mkQ 1))) = J I := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker, mem_J_iff, ← hz]
  change a • q (I.mkQ 1) = 0 ↔ _
  rw [← he, ← map_smul, smul_eq_mul, mul_one]

/-- Growth formulation of integration for every left ideal, including the unit ideal. -/
theorem integration [CharZero K] (I : Ideal (A K n))
    (h : IsHolonomic K (Idx n) (A K n ⧸ I)) : IsHolonomic K Bool (P K ⧸ J I) := by
  obtain ⟨Q,ag,km,pm,st,q,hQ,_,he,hz⟩ := iterated h
  let f := orbit (K := K) (q (I.mkQ 1))
  have eq : LinearMap.ker f = J I := annihilator I q he hz
  rw [← eq]
  exact of_injective (f.range.subtype.comp f.quotKerEquivRange.toLinearMap)
    (f.range.subtype_injective.comp f.quotKerEquivRange.injective) hQ

end HGM.T5.IntegrationGrowth
