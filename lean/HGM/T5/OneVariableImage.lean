module

public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic

/-! Elimination of one Weyl variable by the cokernel of its derivative. -/
public section
noncomputable section

namespace HGM.T5.OneVariable
open Module WeylAlgebra

variable {K σ M : Type*} [Field K] [AddCommGroup M] [Module K M]

private theorem dimension {N : Type*} [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (V : Submodule K M) [Module.Finite K V] :
    finrank K (V.map f) + finrank K (LinearMap.ker f ⊓ V : Submodule K M) = finrank K V := by
  have h := (LinearMap.ker (f.domRestrict V)).finrank_quotient_add_finrank
  rw [(f.domRestrict V).quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict] at h
  rw [inf_comm, ← (Submodule.submoduleOfEquivInf (LinearMap.ker f) V).finrank_eq]
  exact h

variable [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]

def act (a : WeylAlgebra K σ) : M →ₗ[K] M where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' c x := smul_comm a c x

variable (i : σ) (Γ : ℕ → Submodule K M)

def horizontal (k : ℕ) := LinearMap.ker (act (D K i)) ⊓ Γ k

private def tower (k j : ℕ) : Submodule K M :=
  ⨆ l ≤ j, (horizontal i Γ k).map (act (X K i ^ l))

private theorem base_le (k j : ℕ) : horizontal i Γ k ≤ tower i Γ k j := by
  refine le_iSup_of_le 0 (le_iSup_of_le (Nat.zero_le j) ?_)
  exact fun x hx => ⟨x, hx, by change X K i ^ 0 • x = x; simp⟩

private theorem tower_le (h : IsBernsteinFiltration K σ Γ) (k j : ℕ) :
    tower i Γ k j ≤ Γ (j+k) := by
  refine iSup_le fun l => iSup_le fun hlj => ?_
  rintro _ ⟨x, hx, rfl⟩
  apply h.mono (Nat.add_le_add_right hlj k)
  change X K i ^ l • x ∈ Γ (l+k)
  induction l with
  | zero => simpa using hx.2
  | succ l ih =>
    rw [pow_succ', mul_smul, show l+1+k = 1+(l+k) by omega]
    exact h.smul_mem (X_mem_bernsteinFiltration_one i) (ih (by omega))

variable [CharZero K]

private theorem tower_image (k j : ℕ) :
    tower i Γ k j ≤ (tower i Γ k (j+1)).map (act (D K i)) := by
  refine iSup_le fun l => iSup_le fun hlj => ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz : D K i • x = 0 := hx.1
  have hn : ((l+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have hv : X K i ^ (l+1) • x ∈ tower i Γ k (j+1) :=
    (le_iSup_of_le (l+1) (le_iSup_of_le (Nat.succ_le_succ hlj) le_rfl) :
      (horizontal i Γ k).map (act (X K i ^ (l+1))) ≤ tower i Γ k (j+1)) ⟨x,hx,rfl⟩
  refine ⟨_, (tower i Γ k (j+1)).smul_mem (((l+1 : ℕ) : K)⁻¹) hv, ?_⟩
  rw [map_smul]
  change _ • (D K i • (X K i ^ (l+1) • x)) = X K i ^ l • x
  rw [← mul_smul, D_mul_X_pow_self, add_smul, mul_smul, hz, smul_zero, zero_add,
    smul_assoc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn]

/-- Differentiation covers the preceding layer, with the base in its kernel. -/
theorem kernel_layers (h : IsBernsteinFiltration K σ Γ)
    (hf : ∀ r, Module.Finite K (Γ r)) (k j : ℕ) :
    (j+1) * finrank K (horizontal i Γ k) ≤ finrank K (Γ (j+k)) := by
  have := hf
  suffices (j+1) * finrank K (horizontal i Γ k) ≤ finrank K (tower i Γ k j) from
    this.trans (Submodule.finrank_mono (tower_le i Γ h k j))
  induction j with
  | zero =>
    have := Submodule.finiteDimensional_of_le (tower_le i Γ h k 0)
    simpa using Submodule.finrank_mono (base_le i Γ k 0)
  | succ j ih =>
    have := Submodule.finiteDimensional_of_le (tower_le i Γ h k (j+1))
    rw [Nat.succ_mul, ← dimension (act (D K i)) (tower i Γ k (j+1))]
    exact Nat.add_le_add (ih.trans (Submodule.finrank_mono (tower_image i Γ k j)))
      (Submodule.finrank_mono (le_inf (show horizontal i Γ k ≤ LinearMap.ker (act (D K i))
        from inf_le_left) (base_le i Γ k (j+1))))

private theorem cancel_growth {a C k d : ℕ}
    (h : (k+1)*a ≤ C * (4*(k+1))^(d+1)) :
    a ≤ C * 4^(d+1) * (k+1)^d := by
  rw [mul_pow, pow_succ (k+1)] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
  exact h.trans_eq (by rw [← mul_assoc, ← mul_assoc, Nat.mul_comm _ (k+1)])

/-- An input exponent d+1 gives exponent d for the horizontal subspace. -/
theorem kernel_bound (h : IsBernsteinFiltration K σ Γ)
    (hf : ∀ r, Module.Finite K (Γ r)) {C d k : ℕ}
    (hb : finrank K (Γ (k+k)) ≤ C * (k+k+1)^(d+1)) :
    finrank K (horizontal i Γ k) ≤ C * 4^(d+1) * (k+1)^d :=
  cancel_growth ((kernel_layers i Γ h hf k k).trans
    (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))

variable {N : Type*} [AddCommGroup N] [Module K N] (q : M →ₗ[K] N)

omit [CharZero K] in
theorem step_bound (h : IsBernsteinFiltration K σ Γ)
    (hf : ∀ r, Module.Finite K (Γ r)) (hq : ∀ x, q (D K i • x) = 0) (r : ℕ) :
    finrank K ((Γ (r+1)).map q) + finrank K (Γ r) ≤
      finrank K (Γ (r+1)) + finrank K (horizontal i Γ r) := by
  have := hf
  have incl : (Γ r).map (act (D K i)) ≤ LinearMap.ker q ⊓ Γ (r+1) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hq x, by rw [Nat.add_comm]; exact h.smul_mem (D_mem_bernsteinFiltration_one i) hx⟩
  have le := Submodule.finrank_mono incl
  have hd := dimension (act (D K i)) (Γ r)
  have he := dimension q (Γ (r+1))
  unfold horizontal
  omega

/- Telescope the step inequalities, keeping the image at k fixed. -/
omit [CharZero K] in
private theorem telescope (h : IsBernsteinFiltration K σ Γ)
    (hf : ∀ r, Module.Finite K (Γ r)) (hq : ∀ x, q (D K i • x) = 0)
    (k n : ℕ) (hn : n ≤ k+1) :
    n * finrank K ((Γ k).map q) ≤ finrank K (Γ (k+n)) +
      n * finrank K (horizontal i Γ (k+k)) := by
  have := hf
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega)
    have hs := step_bound i Γ q h hf hq (k+n)
    have lq := Submodule.finrank_mono (Submodule.map_mono (f := q)
      (h.mono (show k ≤ k+n+1 by omega)))
    have lk : horizontal i Γ (k+n) ≤ horizontal i Γ (k+k) :=
      inf_le_inf_left _ (h.mono (by omega))
    have : Module.Finite K (horizontal i Γ (k+k)) :=
      Submodule.finiteDimensional_of_le (show horizontal i Γ (k+k) ≤ Γ (k+k) from inf_le_right)
    have ld := Submodule.finrank_mono lk
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc k n 1]
    omega

/-- Applies also to any further linear quotient. Sum over k+1 through 2k+1;
the kernel contribution is bounded by the tower of height k over Γ (2k).
Both terms fit inside the dimension budget at 4k+1, even for k = 0. -/
theorem image_bound (h : IsBernsteinFiltration K σ Γ)
    (hf : ∀ r, Module.Finite K (Γ r)) (hq : ∀ x, q (D K i • x) = 0)
    {C d k : ℕ} (hb : finrank K (Γ (4*k+1)) ≤ C * (4*k+2)^(d+1)) :
    finrank K ((Γ k).map q) ≤ (2*C) * 4^(d+1) * (k+1)^d := by
  have := hf
  apply cancel_growth
  have ht := telescope i Γ q h hf hq k (k+1) le_rfl
  have hk := kernel_layers i Γ h hf (k+k) k
  have l₁ := Submodule.finrank_mono (h.mono (show k+(k+1) ≤ 4*k+1 by omega))
  have l₂ := Submodule.finrank_mono (h.mono (show k+(k+k) ≤ 4*k+1 by omega))
  have hb' := hb.trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (show 4*k+2 ≤ 4*(k+1) by omega) (d+1)))
  rw [mul_assoc, two_mul]
  omega

section Descent
variable {τ : Type*} (e : τ ↪ σ) (hne : ∀ j, i ≠ e j)

def inclusion (K : Type*) [Field K] (e : τ ↪ σ) :
    WeylAlgebra K τ →ₐ[K] WeylAlgebra K σ :=
  WeylAlgebra.lift K ⟨(fun j => X K (e j), fun j => D K (e j)),
    fun _ _ => X_mul_X _ _, fun _ _ => D_mul_D _ _,
    fun _ _ h => D_mul_X_of_ne (e.injective.ne h), fun _ => D_mul_X_self _⟩

omit [CharZero K] in
include hne in
theorem commute_inclusion (K : Type*) [Field K] (a : WeylAlgebra K τ) :
    Commute (D K i) (inclusion K e a) := by
  induction a using WeylAlgebra.induction_on with
  | halg r => rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm
  | hX j => unfold inclusion; rw [lift_X]; exact commute_D_X_of_ne (hne j)
  | hD j => unfold inclusion; rw [lift_D]; exact commute_D _ _
  | hadd a b ha hb => rw [map_add]; exact ha.add_right hb
  | hmul a b ha hb => rw [map_mul]; exact ha.mul_right hb

/-- The restricted action, with no assumption on the eliminated direction. -/
abbrev restrictAction (K M : Type*) [Field K] [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (e : τ ↪ σ) :=
  Module.compHom M (inclusion K e).toRingHom

omit [CharZero K] in
theorem restrictTower :
    letI := restrictAction K M e
    IsScalarTower K (WeylAlgebra K τ) M := by
  let := restrictAction K M e
  constructor
  intro c a x
  change inclusion K e (c • a) • x = c • (inclusion K e a • x)
  rw [map_smul, smul_assoc]

/-- Only the retained variables act on this submodule. -/
def derivativeImage (i : σ) (e : τ ↪ σ) (hne : ∀ j, i ≠ e j) :
    letI := restrictAction K M e
    Submodule (WeylAlgebra K τ) M :=
  letI := restrictAction K M e
  { (LinearMap.range (act (M := M) (D K i))).toAddSubmonoid with
    smul_mem' := by
      rintro a _ ⟨x,rfl⟩
      refine ⟨inclusion K e a • x, ?_⟩
      change D K i • (inclusion K e a • x) = inclusion K e a • (D K i • x)
      rw [← mul_smul, ← mul_smul, (commute_inclusion i e hne K a).eq] }

omit [CharZero K] [IsScalarTower K (WeylAlgebra K σ) M] in
theorem image_filtration [Module (WeylAlgebra K τ) N] [IsScalarTower K (WeylAlgebra K τ) N]
    (h : IsBernsteinFiltration K σ Γ)
    (he : ∀ a : WeylAlgebra K τ, ∀ x, q (inclusion K e a • x) = a • q x) :
    IsBernsteinFiltration K τ (fun n => (Γ n).map q) := by
  apply IsBernsteinFiltration.of_generators (fun _ _ hle => Submodule.map_mono (h.mono hle))
  · rintro j n _ ⟨x,hx,rfl⟩
    refine ⟨_, ?_, he (X K j) x⟩
    unfold inclusion
    rw [lift_X, Nat.add_comm]
    exact h.smul_mem (X_mem_bernsteinFiltration_one (e j)) hx
  · rintro j n _ ⟨x,hx,rfl⟩
    refine ⟨_, ?_, he (D K j) x⟩
    unfold inclusion
    rw [lift_D, Nat.add_comm]
    exact h.smul_mem (D_mem_bernsteinFiltration_one (e j)) hx

/-- The actual image filtration, valid also when the derivative is surjective. -/
theorem eliminate [Fintype σ] [Fintype τ]
    (card : Fintype.card σ = Fintype.card τ + 1)
    (hΓ : IsHolonomicFiltration K σ Γ) :
    letI := restrictAction K M e
    letI := restrictTower (K := K) (M := M) e
    let U := derivativeImage (K := K) (M := M) i e hne
    IsHolonomicFiltration K τ (fun n => (Γ n).map (U.mkQ.restrictScalars K)) := by
  let := restrictAction K M e
  have := restrictTower (K := K) (M := M) e
  let U := derivativeImage (K := K) (M := M) i e hne
  let p := U.mkQ.restrictScalars K
  obtain ⟨h, ht, hf, C, k₀, hb⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  refine (isHolonomicFiltration_iff K τ _).mpr ⟨image_filtration Γ p e h
    (fun a x => map_smul U.mkQ a x), ?_, fun r => ?_, ?_⟩
  · change (⨆ n, (Γ n).map p) = ⊤
    rw [← Submodule.map_iSup, ht, Submodule.map_top, LinearMap.range_eq_top]
    exact U.mkQ_surjective
  · have := hf r
    exact Module.Finite.map _ _
  · refine ⟨2*C * 4^(Fintype.card τ+1), k₀, fun k hk => ?_⟩
    have hz : ∀ x, p (D K i • x) = 0 := by
      intro x
      change U.mkQ (D K i • x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x,rfl⟩
    apply image_bound i Γ p h hf hz
    rw [← card]
    exact hb (4*k+1) (by omega)

end Descent
end HGM.T5.OneVariable
