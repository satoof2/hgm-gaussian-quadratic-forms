module

public import HGM.P1.Energy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Real
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} {p : Ray s} {W : ℝ → Vec k} {r t : ℝ}

def IsWeightedSolution (p : Ray s) (W : ℝ → Vec k) : Prop :=
  ∀ t ∈ time p, HasDerivWithinAt W (op (C p t) (W t)) (time p) t

theorem energy_antitone (h : IsWeightedSolution p W) :
    AntitoneOn (fun q => exp (-2 * γ p * q) * ‖W q‖ ^ 2) (time p) := by
  let D := fun q => exp (-2 * γ p * q) * (-2 * γ p) * ‖W q‖ ^ 2 +
    exp (-2 * γ p * q) * (2 * ⟪W q, op (C p q) (W q)⟫_ℝ)
  have hd : ∀ q ∈ time p, HasDerivWithinAt
      (fun y => exp (-2 * γ p * y) * ‖W y‖ ^ 2) (D q) (time p) q := by
    intro q hq
    have de := ((hasDerivAt_id' q).const_mul (-2 * γ p)).exp
    simpa only [mul_one, D] using!
      (de.hasDerivWithinAt.mul (energy_deriv hq (h q hq)).1)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Ico _ _)
    (fun q hq => (hd q hq).continuousWithinAt)
    (fun q hq => (hd q (interior_subset hq)).mono interior_subset) ?_
  intro q hq
  have hmem : q ∈ time p := interior_subset hq
  have bound := mul_le_mul_of_nonneg_left (energy_deriv hmem (h q hmem)).2
    (exp_pos (-2 * γ p * q)).le
  unfold D
  linarith only [bound]

theorem weighted_interval (h : IsWeightedSolution p W)
    (hr : r ∈ time p) (ht : t ∈ time p) (hrt : r ≤ t) :
    ‖W t‖ ≤ exp (γ p * (t-r)) * ‖W r‖ := by
  have bound := energy_antitone h hr ht hrt
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (exp_pos _).le (norm_nonneg _))).mp
  refine le_of_mul_le_mul_left ?_ (exp_pos (-2 * γ p * t))
  refine bound.trans_eq ?_
  rw [mul_pow, ← mul_assoc, sq (exp _), ← exp_add, ← exp_add]
  ring_nf

theorem weighted_from_zero (h : IsWeightedSolution p W) (ht : t ∈ time p) :
    ‖W t‖ ≤ exp (γ p * t) * ‖W 0‖ := by
  simpa using weighted_interval h (zero_mem p) ht ht.1

theorem solution_interval {U : ℝ → Vec k}
    (h : IsSolution p (fun q => U (x p q)))
    (hr : r ∈ time p) (ht : t ∈ time p) (hrt : r ≤ t) :
    ‖w p U t‖ ≤ exp (γ p * (t-r)) * ‖w p U r‖ :=
  weighted_interval (fun _ hq => weighted_solution h hq) hr ht hrt

/-- Evaluation at a fixed vector is continuous linear in the matrix. -/
private def evalAt (b : Vec k) : Mat k →L[ℝ] Vec k :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => op M b
    map_add' := by intros; simp [op]
    map_smul' := by intros; simp [op] }

variable {Φ : ℝ → Mat k}

private theorem evalAt_apply (b : Vec k) (M : Mat k) : evalAt b M = op M b := rfl

theorem conjugate_solution (h : IsPropagator p Φ) (b : Vec k) :
    IsWeightedSolution p (fun q => op (conjugateR s Φ q) b) := by
  intro q hq
  rw [← op_mul_apply]
  have he := (evalAt b).hasFDerivAt.comp_hasDerivWithinAt q (conjugate_ode h hq)
  simpa only [Function.comp_def,evalAt_apply] using! he

theorem conjugate_bound (h : IsPropagator p Φ) (ht : t ∈ time p) :
    opNorm (conjugateR s Φ t) ≤ exp (γ p * t) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro b
  have hb := weighted_from_zero (conjugate_solution h b) ht
  rw [conjugate_initial h] at hb
  simpa only [op, map_one, one_apply_eq_self] using hb

theorem propagator_bound (h : IsPropagator p Φ) (ht : t ∈ time p) :
    opNorm (Φ t) ≤ opNorm (invR s) * opNorm (R s) * exp (γ p * t) := by
  have eq : Φ t = invR s * conjugateR s Φ t * R s := by
    simp only [conjugateR, mul_assoc, invR_R, mul_one]
    rw [← mul_assoc, invR_R, one_mul]
  have hb := conjugate_bound h ht
  change ‖conjugateR s Φ t‖ ≤ _ at hb
  change ‖Φ t‖ ≤ ‖invR s‖ * ‖R s‖ * _
  rw [eq]
  calc
    _ ≤ ‖invR s * conjugateR s Φ t‖ * ‖R s‖ := norm_mul_le _ _
    _ ≤ (‖invR s‖ * exp (γ p * t)) * ‖R s‖ :=
      mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end HGM.P1
