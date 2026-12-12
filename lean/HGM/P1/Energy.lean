module

public import HGM.P1.Symmetrization
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open scoped InnerProductSpace
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} (p : Ray s) (t : ℝ)

theorem C_apply (b : Vec k) (i : Fin k) :
    op (C p t) b i = p.z / 2 * ((s.lam i)⁻¹ * b i) -
      (x p t)⁻¹ * (v s i * ∑ j, v s j * b j) := by
  change (C p t).mulVec (fun j => b j) i = _
  simp only [C, invΛ, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, Finset.mul_sum]

private theorem inner_sum (b c : Vec k) :
    ⟪b, c⟫_ℝ = ∑ i, c i * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]


theorem inner_C_eq (b : Vec k) :
    ⟪b, op (C p t) b⟫_ℝ =
      p.z * (∑ i, b i ^ 2 / s.lam i) / 2 - (∑ i, v s i * b i) ^ 2 / x p t := by
  rw [inner_sum]
  simp only [C_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [sq, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem invΛ_energy_le (s : Spectrum k) (b : Vec k) :
    (∑ i, b i ^ 2 / s.lam i) ≤ ‖b‖ ^ 2 / s.lam (first s) := by
  rw [← real_inner_self_eq_norm_sq, inner_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (s.pos _)
    (s.ordered.monotone (show first s ≤ i from Nat.zero_le _))

variable {t}

/-- This estimate needs no equation for b, so it also applies to forced solutions. -/
theorem inner_C_le (ht : t ∈ time p) (b : Vec k) :
    ⟪b, op (C p t) b⟫_ℝ ≤ γ p * ‖b‖ ^ 2 := by
  rw [inner_C_eq]
  apply (sub_le_self _ (div_nonneg (sq_nonneg _) (x_pos p ht).le)).trans
  calc
    _ ≤ p.z * (‖b‖ ^ 2 / s.lam (first s)) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (invΛ_energy_le s b) (z_pos p).le) (by norm_num)
    _ = _ := by unfold γ; ring

variable {p} {W : ℝ → Vec k}

/-- Keep the derivative witness for use with integrating factors, including at zero. -/
theorem energy_deriv (ht : t ∈ time p)
    (h : HasDerivWithinAt W (op (C p t) (W t)) (time p) t) :
    HasDerivWithinAt (fun q => ‖W q‖ ^ 2)
      (2 * ⟪W t, op (C p t) (W t)⟫_ℝ) (time p) t ∧
    2 * ⟪W t, op (C p t) (W t)⟫_ℝ ≤ 2 * γ p * ‖W t‖ ^ 2 := by
  refine ⟨h.norm_sq, ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (inner_C_le p ht (W t)) (by norm_num)

theorem energy_le (ht : t ∈ time p)
    (h : HasDerivWithinAt W (op (C p t) (W t)) (time p) t) :
    derivWithin (fun q => ‖W q‖ ^ 2) (time p) t ≤ 2 * γ p * ‖W t‖ ^ 2 := by
  obtain ⟨d, bound⟩ := energy_deriv ht h
  rw [d.derivWithin (uniqueDiffOn_Ico 0 p.x₀ t ht)]
  exact bound

theorem weighted_energy_le {U : ℝ → Vec k}
    (h : IsSolution p (fun q => U (x p q))) (ht : t ∈ time p) :
    derivWithin (fun q => ‖w p U q‖ ^ 2) (time p) t ≤ 2 * γ p * ‖w p U t‖ ^ 2 :=
  energy_le ht (weighted_solution h ht)

end HGM.P1
