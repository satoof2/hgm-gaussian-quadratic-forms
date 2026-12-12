module

public import HGM.P1.Residual

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} (p : Ray s) (e : Vec k)

def ramp (t : ℝ) := t • e
def rampForce (t : ℝ) := e - t • op (C p t) e

theorem ramp_initial : ramp e 0 = 0 := zero_smul ℝ e

theorem rampForce_initial : rampForce p e 0 = e := by simp [rampForce]

theorem rampForce_continuous : ContinuousOn (rampForce p e) (time p) := by
  have hx : ContinuousOn (x p) (time p) := continuousOn_const.sub continuousOn_id
  have hc : ContinuousOn (fun t => op (C p t) e) (time p) := by
    simp only [C, op, map_sub, map_smul, sub_apply,
      smul_apply]
    exact continuousOn_const.sub
      ((hx.inv₀ (fun _ ht => (x_pos p ht).ne')).smul continuousOn_const)
  exact continuousOn_const.sub (continuousOn_id.smul hc)

theorem ramp_solution : ForcedSolution p (ramp e) (rampForce p e) := by
  refine ⟨rampForce_continuous p e, fun t _ => ?_⟩
  have d : HasDerivAt (ramp e) e t := by
    simpa only [ramp, one_smul] using! (hasDerivAt_id' t).smul_const e
  have eq : op (C p t) (ramp e t) + rampForce p e t = e := by
    rw [ramp, map_smul, rampForce, add_sub_cancel]
  rw [eq]
  exact d.hasDerivWithinAt

variable {e} {τ t : ℝ}

theorem ramp_norm (he : ‖e‖ = 1) (ht : 0 ≤ t) : ‖ramp e t‖ = t := by
  rw [ramp, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]

/-- Dropping the forcing term accepts a trajectory that exceeds the tolerance. -/
theorem forcing_counterexample (he : ‖e‖ = 1) (hτ : 0 < τ) (hlt : τ < t)
    (ht : t < p.x₀) :
    ForcedSolution p (ramp e) (rampForce p e) ∧
    rampForce p e 0 ≠ 0 ∧ ramp e 0 = 0 ∧
    Real.exp (γ p * t) * ‖ramp e 0‖ = 0 ∧ τ < ‖ramp e t‖ ∧
    τ < contribution p (rampForce p e) t := by
  have htime : t ∈ time p := ⟨(hτ.trans hlt).le, ht⟩
  have hforce : rampForce p e 0 ≠ 0 := by
    rw [rampForce_initial]
    intro hz
    simp [hz] at he
  have hnorm : τ < ‖ramp e t‖ := by rwa [ramp_norm he htime.1]
  refine ⟨ramp_solution p e, hforce, ramp_initial e, by simp [ramp_initial], hnorm, ?_⟩
  have bound := residual_bound (ramp_solution p e) htime
  simp only [ramp_initial, norm_zero, mul_zero, zero_add] at bound
  exact hnorm.trans_le bound

/-- Explicit witnesses exist on every admissible ray. -/
theorem exists_forcing_counterexample :
    ∃ (W r : ℝ → Vec k) (τ t : ℝ), ForcedSolution p W r ∧
      r 0 ≠ 0 ∧ W 0 = 0 ∧ 0 < τ ∧ τ < t ∧ t < p.x₀ ∧
      Real.exp (γ p * t) * ‖W 0‖ = 0 ∧ τ < ‖W t‖ ∧ τ < contribution p r t := by
  let b : Vec k := EuclideanSpace.single (first s) (1 : ℝ)
  have hb : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hτ : 0 < p.x₀ / 4 := by linarith [p.start_pos]
  have hlt : p.x₀ / 4 < p.x₀ / 2 := by linarith [p.start_pos]
  have ht : p.x₀ / 2 < p.x₀ := by linarith [p.start_pos]
  obtain ⟨sol, hr, hw, rest⟩ := forcing_counterexample p hb hτ hlt ht
  exact ⟨_, _, _, _, sol, hr, hw, hτ, hlt, ht, rest⟩

end HGM.P1
