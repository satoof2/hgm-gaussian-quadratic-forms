module

public import HGM.P1.Energy
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Real Set Filter
open scoped InnerProductSpace Interval Topology
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} {p : Ray s} {W r : ℝ → Vec k} {T t δ : ℝ}

structure ForcedSolution (p : Ray s) (W r : ℝ → Vec k) : Prop where
  continuous : ContinuousOn r (time p)
  ode : ∀ t ∈ time p, HasDerivWithinAt W (op (C p t) (W t) + r t) (time p) t

def contribution (p : Ray s) (r : ℝ → Vec k) (T : ℝ) :=
  ∫ q in (0:ℝ)..T, exp (γ p * (T-q)) * ‖r q‖

private theorem regularized_le (ht : t ∈ time p) (b f : Vec k) (hd : 0 < δ) :
    2 * ⟪b, op (C p t) b + f⟫_ℝ / (2 * √(‖b‖^2 + δ)) ≤
      γ p * √(‖b‖^2 + δ) + ‖f‖ := by
  have hp : 0 < ‖b‖^2 + δ := by positivity
  have hb : ‖b‖ ≤ √(‖b‖^2 + δ) := by
    rw [← Real.sqrt_sq (norm_nonneg b)] at ⊢
    simp only [Real.sq_sqrt (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hd.le)
  rw [div_le_iff₀ (by positivity : 0 < 2 * √(‖b‖^2 + δ)), inner_add_right]
  have h1 := (inner_C_le p ht b).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le) (gamma_pos p).le)
  have h2 := (real_inner_le_norm b f).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg f))
  rw [← Real.sq_sqrt hp.le] at h1
  linarith only [h1, h2]

private theorem compare_integral {F D g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ q ∈ Icc 0 T, HasDerivWithinAt F (D q) (Icc 0 T) q)
    (hle : ∀ q ∈ Icc 0 T, D q ≤ g q) :
    F T ≤ F 0 + ∫ q in (0:ℝ)..T, g q := by
  let J := fun y => ∫ q in (0:ℝ)..y, g q
  have d (q) (hq : q ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => F y - J y) (D q - g q) (Icc 0 T) q := by
    have : Fact (q ∈ Icc 0 T) := ⟨hq⟩
    have hc : ContinuousOn g (uIcc 0 q) := by
      rw [uIcc_of_le hq.1]
      exact hg.mono (Icc_subset_Icc_right hq.2)
    exact (hd q hq).sub (intervalIntegral.integral_hasDerivWithinAt_right
      (s := Icc 0 T) (t := Icc 0 T) hc.intervalIntegrable
      ⟨Icc 0 T, self_mem_nhdsWithin, hg.aestronglyMeasurable measurableSet_Icc⟩ (hg q hq))
  have anti : AntitoneOn (fun y => F y - J y) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun q => D q - g q) (convex_Icc _ _)
      (fun q hq => (d q hq).continuousWithinAt)
      (fun q hq => (d q (interior_subset hq)).mono interior_subset)
      (fun q hq => sub_nonpos.mpr (hle q (interior_subset hq)))
  simpa [J, sub_le_iff_le_add] using! anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

private theorem regularized_bound (h : ForcedSolution p W r) (hT : T ∈ time p)
    (hd : 0 < δ) :
    √(‖W T‖^2 + δ) ≤ exp (γ p * T) * √(‖W 0‖^2 + δ) + contribution p r T := by
  let E := fun q => exp (γ p * (T-q))
  let N := fun q => √(‖W q‖^2 + δ)
  let dN := fun q => 2 * ⟪W q, op (C p q) (W q) + r q⟫_ℝ / (2 * N q)
  have sub : Icc 0 T ⊆ time p := fun _ hq => ⟨hq.1, hq.2.trans_lt hT.2⟩
  have dg (q) (hq : q ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => E y * N y)
        (E q * (γ p * -1) * N q + E q * dN q) (Icc 0 T) q := by
    have dn : HasDerivWithinAt N (dN q) (Icc 0 T) q :=
      (((h.ode q (sub hq)).mono sub).norm_sq.add_const δ).sqrt
        (ne_of_gt (by positivity : 0 < ‖W q‖^2 + δ))
    exact (((hasDerivAt_id' q).const_sub T).const_mul (γ p)).exp.hasDerivWithinAt.mul dn
  have hc : ContinuousOn (fun q => E q * ‖r q‖) (Icc 0 T) :=
    (show Continuous E by unfold E; fun_prop).continuousOn.mul (h.continuous.mono sub).norm
  have bound := compare_integral hT.1 hc dg (by
    intro q hq
    have hs : dN q ≤ γ p * N q + ‖r q‖ := regularized_le (sub hq) _ _ hd
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ E q from (exp_pos _).le)])
  simpa [E, N, contribution] using! bound

/-- The limit uses continuity in δ only at the two endpoints. -/
theorem residual_bound (h : ForcedSolution p W r) (hT : T ∈ time p) :
    ‖W T‖ ≤ exp (γ p * T) * ‖W 0‖ + contribution p r T := by
  have lim (q : ℝ) : Tendsto (fun d : ℝ => √(‖W q‖^2 + d)) (𝓝[>] 0) (𝓝 ‖W q‖) := by
    have hc : Continuous (fun d : ℝ => √(‖W q‖^2 + d)) := by fun_prop
    simpa only [add_zero, Real.sqrt_sq (norm_nonneg _)] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  exact le_of_tendsto_of_tendsto (lim T)
    (((lim 0).const_mul (exp (γ p * T))).add_const (contribution p r T))
    (eventually_mem_nhdsWithin.mono fun _ hd => regularized_bound h hT hd)

theorem residual_budget {ε : ℝ} (h : ForcedSolution p W r) (hT : T ∈ time p)
    (h0 : ‖W 0‖ ≤ ε) :
    ‖W T‖ ≤ exp (γ p * T) * ε + contribution p r T :=
  (residual_bound h hT).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h0 (exp_pos _).le) _)

private theorem kernel_integrable (hc : ContinuousOn r (time p)) (hT : T ∈ time p) :
    IntervalIntegrable (fun q => exp (γ p * (T-q)) * ‖r q‖) MeasureTheory.volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT.1]
  exact (show Continuous (fun q => exp (γ p * (T-q))) by fun_prop).continuousOn.mul
    (hc.mono (show Icc 0 T ⊆ time p from fun _ hq => ⟨hq.1, hq.2.trans_lt hT.2⟩)).norm

theorem contribution_add_le {f g : ℝ → Vec k} (hf : ContinuousOn f (time p))
    (hg : ContinuousOn g (time p)) (hT : T ∈ time p) :
    contribution p (f + g) T ≤ contribution p f T + contribution p g T := by
  have fi := kernel_integrable hf hT
  have gi := kernel_integrable hg hT
  unfold contribution
  rw [← intervalIntegral.integral_add fi gi]
  apply intervalIntegral.integral_mono_on hT.1 (kernel_integrable (hf.add hg) hT) (fi.add gi)
  intro q _
  simp only [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le

/-- The M mismatch enters with the reverse-time sign from PA2. -/
def mismatch (p : Ray s) (m n : Moments k) (q : ℝ) :=
  -op (R s * forcing p) (deltaM p m n (x p q))

variable {m n : Moments k}

theorem mismatch_solution (hm : RadialData p m) (hn : RadialData p n)
    (hc : ContinuousOn (mismatch p m n) (time p)) :
    ForcedSolution p (w p (deltaS p m n)) (mismatch p m n) := by
  refine ⟨hc, fun q hq => ?_⟩
  simpa only [mismatch, sub_eq_add_neg] using
    (weighted_perturbation hm hn hq).hasDerivWithinAt (s := time p)

theorem split_residual_bound (hm : ContinuousOn (mismatch p m n) (time p))
    (hr : ContinuousOn r (time p))
    (hode : ∀ q ∈ time p, HasDerivWithinAt W
      (op (C p q) (W q) + mismatch p m n q + r q) (time p) q)
    (hT : T ∈ time p) :
    ‖W T‖ ≤ exp (γ p * T) * ‖W 0‖ + contribution p (mismatch p m n) T +
      contribution p r T := by
  have h : ForcedSolution p W (mismatch p m n + r) := by
    refine ⟨hm.add hr, fun q hq => ?_⟩
    simpa only [Pi.add_apply, add_assoc] using! hode q hq
  rw [add_assoc]
  exact (residual_bound h hT).trans (add_le_add_right (contribution_add_le hm hr hT) _)

end HGM.P1
