module

public import HGM.P1.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Real
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} {p : Ray s} {W : ℝ → Vec k}
variable {ε τ t : ℝ}

/-- A finite sufficient distance is only used for positive initial budgets. -/
def safeDistance (p : Ray s) (ε τ : ℝ) (_hε : 0 < ε) : ℝ :=
  log (τ / ε) / γ p

theorem safeDistance_eq (p : Ray s) (hε : 0 < ε) :
    safeDistance p ε τ hε =
      2 * s.lam (first s) / p.z * log (τ / ε) := by
  unfold safeDistance γ
  rw [div_div_eq_mul_div]
  ring

theorem safeDistance_nonneg (p : Ray s) (hε : 0 < ε) (hτ : ε ≤ τ) :
    0 ≤ safeDistance p ε τ hε :=
  div_nonneg (log_nonneg ((one_le_div hε).mpr hτ)) (gamma_pos p).le

/-- Equivalence for the exponential majorant alone, independent of the solution. -/
theorem budget_iff (p : Ray s) (hε : 0 < ε) (hτ : ε ≤ τ) :
    exp (γ p * t) * ε ≤ τ ↔ t ≤ safeDistance p ε τ hε := by
  rw [← le_div_iff₀ hε, ← Real.le_log_iff_exp_le (div_pos (hε.trans_le hτ) hε),
    safeDistance, le_div_iff₀ (gamma_pos p), mul_comm (γ p)]

theorem safe_interval (h : IsWeightedSolution p W) (hinit : ‖W 0‖ ≤ ε)
    (hε : 0 < ε) (hτ : ε ≤ τ) (ht : t ∈ time p)
    (hd : t ≤ safeDistance p ε τ hε) :
    ∀ r ∈ Set.Icc 0 t, ‖W r‖ ≤ τ := by
  intro r hr
  have hr' : r ∈ time p := ⟨hr.1, hr.2.trans_lt ht.2⟩
  exact (weighted_from_zero h hr').trans
    ((mul_le_mul_of_nonneg_left hinit (exp_pos _).le).trans
      ((budget_iff p hε hτ).mpr (hr.2.trans hd)))

theorem safeDistance_equal (p : Ray s) (hε : 0 < ε) :
    safeDistance p ε ε hε = 0 := by
  simp [safeDistance, div_self hε.ne']

theorem equal_budget_time (hε : 0 < ε) (ht : t ∈ time p) :
    t ≤ safeDistance p ε ε hε ↔ t = 0 := by
  rw [safeDistance_equal]
  exact ⟨fun h => le_antisymm h ht.1, fun h => h.le⟩

/-- A zero initial budget bypasses the logarithm completely. -/
theorem zero_budget (h : IsWeightedSolution p W) (hinit : ‖W 0‖ ≤ 0)
    (ht : t ∈ time p) : W t = 0 := by
  apply norm_le_zero_iff.mp
  exact (weighted_from_zero h ht).trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hinit)

theorem zero_budget_safe (h : IsWeightedSolution p W) (hinit : ‖W 0‖ ≤ 0)
    (hτ : 0 ≤ τ) : ∀ t ∈ time p, ‖W t‖ ≤ τ := by
  intro t ht
  rw [zero_budget h hinit ht, norm_zero]
  exact hτ

theorem safe_entire_time (h : IsWeightedSolution p W) (hinit : ‖W 0‖ ≤ ε)
    (hε : 0 < ε) (hτ : ε ≤ τ) (hd : p.x₀ ≤ safeDistance p ε τ hε) :
    ∀ t ∈ time p, ‖W t‖ ≤ τ := by
  intro t ht
  exact safe_interval h hinit hε hτ ht (ht.2.le.trans hd) t ⟨ht.1, le_rfl⟩

end HGM.P1
