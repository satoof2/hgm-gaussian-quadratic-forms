module

public import HGM.Reference.BivariateInversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HGM.Reference.BivariateInversion

private def kernel (T t : ℝ) :=
  (1 - exp (-t*T) * (t * sin T + cos T)) * (1 + t^2)⁻¹

private theorem finite_integral (T : ℝ) (hT : 0 ≤ T) :
    Si T = ∫ t in Ioi (0:ℝ), kernel T t := by
  let f := fun x t : ℝ => sin x * exp (-x*t)
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff (by unfold Function.uncurry f; fun_prop)).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx.1) 0).const_mul (sin x)
    · apply (continuous_sinc.norm.integrableOn_Icc (a := 0) (b := T) |>.mono_set Ioc_subset_Icc_self).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [Function.uncurry, f, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
        integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hx.1), mul_zero, exp_zero,
        sinc_of_ne_zero hx.1.ne', abs_div, abs_of_pos hx.1]
      ring
  unfold Si
  rw [intervalIntegral.integral_of_le hT]
  trans ∫ x in Ioc 0 T, ∫ t in Ioi (0:ℝ), f x t
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only [f]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hx.1), sinc_of_ne_zero hx.1.ne']
    simp
    ring
  rw [integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [← intervalIntegral.integral_of_le hT]
  let g := fun x => -exp (-x*t) * (t * sin x + cos x) * (1+t^2)⁻¹
  have hd : ∀ x : ℝ, HasDerivAt g (f x t) x := by
    intro x
    have h := hasDerivAt_id' x
    unfold g f
    convert (((h.neg.mul_const t).exp.neg.mul
      ((h.sin.const_mul t).add h.cos)).mul_const (1+t^2)⁻¹) using 1
    simp only [Pi.neg_apply, Pi.add_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp [g, kernel, neg_mul, mul_comm T t]
  ring

private theorem osc_bound (T t : ℝ) (ht : 0 < t) :
    |exp (-t*T) * (t * sin T + cos T)| ≤ exp (-t*T) * (t+1) := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_cos_le_one _))
  rw [abs_mul, abs_of_pos ht]
  exact mul_le_of_le_one_right ht.le (abs_sin_le_one _)

/-- The Dirichlet integral, with a finite upper cutoff before taking the limit. -/
theorem dirichlet_limit : DirichletLimit := by
  unfold DirichletLimit
  have h := integral_Ioi_inv_one_add_sq (i := 0)
  rw [arctan_zero, sub_zero] at h
  rw [← h]
  apply Tendsto.congr' (f₁ := fun T => ∫ t in Ioi (0:ℝ), kernel T t)
    ((eventually_ge_atTop 0).mono fun T hT => (finite_integral T hT).symm)
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => 2 * (1 + t^2)⁻¹)
  · exact Eventually.of_forall fun T => (show Continuous (kernel T) by
      unfold kernel; fun_prop (disch := intro x; positivity)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with T hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hb : exp (-t*T) * (t+1) ≤ 1 := by
      rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
      exact le_trans (by nlinarith : t+1 ≤ t*T+1) (add_one_le_exp _)
    unfold kernel
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1+t^2)⁻¹)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith [osc_bound T t ht])
  · exact (integrable_inv_one_add_sq.const_mul 2).integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hz : Tendsto (fun T => exp (-t*T) * (t*sin T + cos T)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_abs_tendsto_zero _ |>.mpr
      apply squeeze_zero (fun _ => abs_nonneg _) (fun T => osc_bound T t ht)
      simpa [Function.comp_def, neg_mul, mul_comm t] using
        (tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_mul_const ht)).mul_const (t+1)
    simpa [kernel] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub hz).mul_const (1+t^2)⁻¹

open HGM.Normal HGM.Fourier ProbabilityTheory

/-- Both marginals and the joint Gaussian CDF, with the scalar limit proved above. -/
theorem model_cdf {k : ℕ} (S : Spectrum k)
    (e : OrthonormalBasis (Index S) ℝ (Space S)) (x y : ℝ) :
    let Fx := (standard (Index S)).real {z | X S e z ≤ x}
    let Fy := (standard (Index S)).real {z | Y S e z ≤ y}
    let g := centered S e x y
    Tendsto (fun T => 1/2 - ∫ u in Ioc 0 T, (g u 0).im / (π*u)) atTop (𝓝 Fx) ∧
    Tendsto (fun T => 1/2 - ∫ v in Ioc 0 T, (g 0 v).im / (π*v)) atTop (𝓝 Fy) ∧
    Tendsto (fun T => (Fx+Fy)/2 - 1/4 + ∫ p in Ioc (0:ℝ) T ×ˢ Ioc (0:ℝ) T,
      (g p.1 (-p.2) - g p.1 p.2).re / (2 * π^2 * p.1 * p.2))
      atTop (𝓝 (F S e x y)) :=
  model_inversion S e x y dirichlet_limit

end HGM.Reference.BivariateInversion
