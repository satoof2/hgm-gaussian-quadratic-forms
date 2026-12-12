module

public import HGM.T5.DifferentialPBW
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive

@[expose] public section
noncomputable section
namespace HGM.T5.DifferentialPBW
open WeylAlgebra Algebra.Filtration

variable {σ : Type} {k l : ℕ} {u v : WeylAlgebra ℂ σ}
local notation "B" => universalPbwBasis ℂ σ

private theorem lower (n : ℕ) : prev (F σ) n ≤ F σ n := by
  cases n with
  | zero => rw [prev_zero]; exact bot_le
  | succ n => rw [prev_succ]; exact monotone_F (Nat.le_succ n)

theorem D_basis (i : σ) (γ δ : σ →₀ ℕ) :
    D ℂ i * B (γ, δ) = B (γ, Finsupp.single i 1 + δ) +
      γ i • B (γ - Finsupp.single i 1, δ) := by
  have h : D ℂ i * XMonomial ℂ γ = XMonomial ℂ γ * D ℂ i +
      γ i • XMonomial ℂ (γ - Finsupp.single i 1) := by
    conv_lhs =>
      rw [← one_smul ℂ (XMonomial ℂ γ), ← ofMvPolynomialX_monomial, D_mul_ofMvPolynomialX,
        MvPolynomial.pderiv_monomial, one_mul, ofMvPolynomialX_monomial,
        ofMvPolynomialX_monomial, one_smul, Nat.cast_smul_eq_nsmul]
  simp only [universalPbwBasis_apply, ← mul_assoc, h, add_mul, smul_mul_assoc,
    DMonomial_add, DMonomial_single_one]

private theorem from_lower {a b : WeylAlgebra ℂ σ}
    (h : a - b ∈ prev (F σ) k) (hb : b ∈ F σ k) : a ∈ F σ k := by
  simpa using add_mem (lower k h) hb

/-- Move the last derivative of the left factor across the right coefficient.
The correction consumes that derivative without adding one on the right. -/
theorem basis_product (α β γ δ : σ →₀ ℕ) (hb : β.degree ≤ k) (hd : δ.degree ≤ l) :
    B (α, β) * B (γ, δ) - B (α + γ, β + δ) ∈ prev (F σ) (k + l) := by
  induction k generalizing β γ δ l with
  | zero =>
    have h := (Finsupp.degree_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero hb)
    rw [universalPbwBasis_mul_eq_of_zero _ _ _ _ (.inl h), sub_self]
    exact zero_mem _
  | succ k ih =>
    by_cases hz : β = 0
    · rw [universalPbwBasis_mul_eq_of_zero _ _ _ _ (.inl hz), sub_self]
      exact zero_mem _
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    let e := Finsupp.single i (1 : ℕ)
    let b := β - e
    have split : β = b + e :=
      (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)).symm
    have h1 : e.degree = 1 := Finsupp.degree_single _ _
    have h2 : b.degree ≤ k := by rw [split, map_add, h1] at hb; omega
    have main := ih b γ (e + δ) (l := l + 1) h2 (by rw [map_add, h1]; omega)
    have corr := from_lower (ih b (γ - e) δ h2 hd)
      (basis_mem _ _ (by rw [map_add]; omega))
    have eq : B (α, β) = B (α, b) * D ℂ i := by
      rw [split]
      simp [e, DMonomial_add, mul_assoc]
    rw [eq, mul_assoc, D_basis, mul_add, mul_smul_comm, split, add_assoc b,
      add_sub_right_comm, Nat.succ_add, prev_succ]
    rw [← add_assoc, prev_succ] at main
    exact add_mem main (nsmul_mem corr (γ i))

theorem product_bounds (hu : u ∈ F σ k) (hv : v ∈ F σ l) :
    u * v ∈ F σ (k + l) ∧ u * v - v * u ∈ prev (F σ) (k + l) := by
  unfold F at hu hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by
      rw [add_mul, mul_add, add_sub_add_comm]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩)
    (fun r x _ hx => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩) hu
  rintro _ ⟨⟨α, β⟩, hb, rfl⟩
  change β.degree ≤ k at hb
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by
      rw [mul_add, add_mul, add_sub_add_comm]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩)
    (fun r x _ hx => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩) hv
  rintro _ ⟨⟨γ, δ⟩, hd, rfl⟩
  change δ.degree ≤ l at hd
  have h := basis_product α β γ δ hb hd
  have g := basis_product γ δ α β hd hb
  rw [add_comm γ, add_comm δ, add_comm l] at g
  exact ⟨from_lower h (basis_mem _ _ (by rw [map_add]; omega)),
    by simpa only [sub_sub_sub_cancel_right] using sub_mem h g⟩

instance graded : SetLike.GradedMonoid (F σ) where
  one_mem := by simpa using XMonomial_mem (0 : σ →₀ ℕ)
  mul_mem {_ _ _ _} hu hv := (product_bounds hu hv).1

instance ringFiltration : IsRingFiltration (F σ) (prev (F σ)) :=
  Algebra.Filtration.isRingFiltration monotone_F

instance almostCommutative : IsAlmostCommutative (F σ) where
  commutator_mem_prev {_ _ _ _} hu hv := (product_bounds hu hv).2

instance exhaustiveF : IsExhaustive (F σ) :=
  (isExhaustive_iff_forall_exists_mem monotone_F).mpr exhaustive

theorem commute_zero (hu : u ∈ F σ 0) (hv : v ∈ F σ 0) : u * v = v * u := by
  simpa [sub_eq_zero] using (product_bounds hu hv).2

end HGM.T5.DifferentialPBW
