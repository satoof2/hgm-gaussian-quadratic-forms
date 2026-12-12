module

public import HGM.Fourier.Average
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter HGM.Normal
open scoped Topology Real FourierTransform
namespace HGM.Fourier

section Inversion
variable (μ : Measure ℝ)

def freqFun (t : ℝ) := transform μ (2 * π * t)

private def phase (x t : ℝ) : ℂ := Real.fourierChar (-(x*t))

@[fun_prop] private lemma phase_cont : Continuous (Function.uncurry phase) := by
  unfold Function.uncurry phase
  exact (Real.continuous_fourierChar.comp (continuous_fst.mul continuous_snd).neg).subtype_val

@[simp] private lemma phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := Circle.norm_coe _

private lemma freq_eq (t : ℝ) : freqFun μ t = ∫ y, phase y t ∂μ := by
  rw [freqFun, transform_fourier, mul_div_cancel_left₀ _ (by positivity),
    Fourier.fourierIntegral_def]
  simp [phase, Circle.smul_def]

private lemma ft (f : ℝ → ℂ) (t : ℝ) : 𝓕 f t = ∫ x, phase x t * f x := by
  simp [Real.fourier_real_eq, phase, Circle.smul_def]

def inverseDensity (x : ℝ) := (𝓕⁻ (freqFun μ) x).re

theorem freq_integrable (h : Integrable (transform μ)) : Integrable (freqFun μ) :=
  (integrable_comp_mul_left_iff _ (by positivity : (2:ℝ)*π ≠ 0)).mpr h

theorem inverse_continuous (h : Integrable (transform μ)) : Continuous (inverseDensity μ) := by
  have hc : Continuous (𝓕 (freqFun μ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (freq_integrable μ h)
  unfold inverseDensity
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Complex.continuous_re.comp (hc.comp continuous_neg)

variable [IsFiniteMeasure μ]
set_option maxHeartbeats 1200000
private lemma pairing (h : Integrable (transform μ)) {f : ℝ → ℂ}
    (hf : Integrable f) (hm : Measurable f)
    (hc : ContinuousAt (fun x => ∫ y, f (y-x) ∂μ) 0) :
    (∫ y, f y ∂μ) = ∫ y, 𝓕⁻ (freqFun μ) y * f y := by
  let g := fun x => ∫ y, f (y-x) ∂μ
  have hp : Integrable (fun p : ℝ × ℝ => f (p.1-p.2)) (μ.prod volume) := by
    apply (integrable_prod_iff (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => hf.comp_sub_left y), ?_⟩
    simpa only [Pi.sub_apply,Function.comp_apply, integral_sub_left_eq_self (fun x => ‖f x‖)] using
      (integrable_const (μ := μ) (∫ x, ‖f x‖))
  have hg : Integrable g := hp.integral_prod_right
  have eq (t : ℝ) : 𝓕 g t = ∫ y, freqFun μ t * phase t (-y) * f y := by
    rw [ft, freq_eq]
    simp only [g, ← integral_const_mul]
    rw [integral_integral_swap]
    · simp_rw [← integral_mul_const]
      symm
      rw [integral_integral_swap]
      · symm
        apply integral_congr_ae
        filter_upwards with z
        rw [← integral_sub_left_eq_self (fun y => phase z t * phase t (-y) * f y) volume z]
        apply integral_congr_ae
        filter_upwards with x
        simp only [phase, Real.fourierChar_apply, ← Complex.exp_add]
        push_cast
        ring_nf
      · apply ((integrable_const (μ := μ) (1:ℝ)).mul_prod hf.norm).swap.mono'
        · apply Measurable.aestronglyMeasurable
          unfold Function.uncurry
          have ha : Continuous (fun p : ℝ × ℝ => phase p.2 t) :=
            by unfold phase; have := Real.continuous_fourierChar; fun_prop
          have hb : Continuous (fun p : ℝ × ℝ => phase t (-p.1)) :=
            by unfold phase; have := Real.continuous_fourierChar; fun_prop
          exact (ha.mul hb).measurable.mul (hm.comp measurable_fst)
        · filter_upwards with p
          simp [Function.uncurry]
    · apply hp.swap.norm.mono'
      · have ha : Continuous (fun p : ℝ × ℝ => phase p.1 t) :=
          by unfold phase; have := Real.continuous_fourierChar; fun_prop
        exact (ha.measurable.mul (hm.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
      · filter_upwards with p
        simp [Function.uncurry]
  have hi : Integrable (fun p : ℝ × ℝ => freqFun μ p.1 * phase p.1 (-p.2) * f p.2) := by
    apply ((freq_integrable μ h).norm.mul_prod hf.norm).mono'
    · have ha : Continuous (fun p : ℝ × ℝ => phase p.1 (-p.2)) :=
        by unfold phase; have := Real.continuous_fourierChar; fun_prop
      exact (((freq_integrable μ h).aestronglyMeasurable.comp_fst.mul
        ha.aestronglyMeasurable).mul (hm.comp measurable_snd).aestronglyMeasurable)
    · filter_upwards with p
      simp
  have hi' : Integrable (𝓕 g) := by rw [funext eq]; exact hi.integral_prod_left
  have hinv := hg.fourierInv_fourier_eq hi' hc
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, ft] at hinv
  simp only [show ∀ x, phase x 0 = 1 by simp [phase], one_mul, funext eq] at hinv
  rw [integral_integral_swap hi] at hinv
  simpa only [g, sub_zero, Real.fourierInv_eq_fourier_neg, ft,
    integral_mul_const, mul_comm (freqFun μ _) (phase _ _)] using! hinv.symm

theorem inverse_interval [NullSingletonClass μ] (h : Integrable (transform μ)) (a b : ℝ) :
    μ.real (Icc a b) = ∫ y in Icc a b, inverseDensity μ y := by
  let f := (Icc a b).indicator (fun _ => (1:ℂ))
  have hm : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have hc : ContinuousAt (fun x => ∫ y, f (y-x) ∂μ) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun x => (hm.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => ae_of_all _ fun y => by
        by_cases hy : y-x ∈ Icc a b <;> simp [f, hy]
    · exact integrable_const _
    · filter_upwards [show ∀ᵐ y ∂μ, y ≠ a by simp [ae_iff], show ∀ᵐ y ∂μ, y ≠ b by simp [ae_iff]] with y ha hb
      apply tendsto_const_nhds.congr'
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min
        (abs_pos.mpr (sub_ne_zero.mpr ha)) (abs_pos.mpr (sub_ne_zero.mpr hb)))] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at hx
      have he : y - x ∈ Icc a b ↔ y - 0 ∈ Icc a b := by
        simp only [mem_Icc]
        obtain ⟨h1,h2⟩ := abs_lt.mp hx.1
        obtain ⟨h3,h4⟩ := abs_lt.mp hx.2
        have ha' : y-x ≥ a ↔ y-0 ≥ a := by
          rcases lt_or_gt_of_ne ha with h|h
          · rw [abs_of_neg (sub_neg.mpr h)] at h1; constructor <;> intro <;> linarith
          · rw [abs_of_pos (sub_pos.mpr h)] at h2; constructor <;> intro <;> linarith
        have hb' : y-x ≤ b ↔ y-0 ≤ b := by
          rcases lt_or_gt_of_ne hb with h|h
          · rw [abs_of_neg (sub_neg.mpr h)] at h3; constructor <;> intro <;> linarith
          · rw [abs_of_pos (sub_pos.mpr h)] at h4; constructor <;> intro <;> linarith
        exact and_congr ha' hb'
      by_cases hy : y - 0 ∈ Icc a b
      · rw [show f (y-x) = 1 from indicator_of_mem (he.mpr hy) _, show f (y-0) = 1 from indicator_of_mem hy _]
      · rw [show f (y-x) = 0 from indicator_of_notMem (mt he.mp hy) _, show f (y-0) = 0 from indicator_of_notMem hy _]
  have hp := pairing μ h hf hm hc
  simp only [f, ← indicator_mul_right, mul_one, integral_indicator measurableSet_Icc,
    setIntegral_const, Complex.real_smul] at hp
  have hi : IntegrableOn (𝓕⁻ (freqFun μ)) (Icc a b) := by
    have hc' : Continuous (𝓕 (freqFun μ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner (freq_integrable μ h)
    simp_rw [show 𝓕⁻ (freqFun μ) = (𝓕 (freqFun μ)) ∘ Neg.neg from
      funext (Real.fourierInv_eq_fourier_neg _)]
    exact (hc'.comp continuous_neg).integrableOn_Icc
  have hr := integral_re hi
  change (∫ y in Icc a b, inverseDensity μ y) = (∫ y in Icc a b, 𝓕⁻ (freqFun μ) y).re at hr
  rw [hr, ← hp]
  simp

end Inversion

open scoped ComplexConjugate

theorem transform_neg (μ : Measure ℝ) (t : ℝ) :
    transform μ (-t) = conj (transform μ t) := by
  rw [transform, transform, ← integral_conj]
  simp [← Complex.exp_conj]

theorem inverse_zero (μ : Measure ℝ) (h : Integrable (transform μ)) :
    inverseDensity μ 0 = (∫ t in Ioi (0:ℝ), (transform μ t).re) / π := by
  have he (t : ℝ) : (transform μ (-t)).re = (transform μ t).re := by
    rw [transform_neg]; simp
  have hi : Integrable (fun t => (transform μ t).re) := h.re
  have hs := integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hi
  rw [compl_Iic] at hs
  have hl := integral_comp_neg_Iic 0 (fun t => (transform μ t).re)
  simp only [he, neg_zero] at hl
  rw [hl] at hs
  have hr := integral_re h
  change (∫ t, (transform μ t).re) = (∫ t, transform μ t).re at hr
  rw [inverseDensity, Real.fourierInv_eq_fourier_neg, neg_zero, ft]
  simp only [show ∀ x, phase x 0 = 1 by simp [phase], one_mul, freqFun,
    Measure.integral_comp_mul_left, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← hr, ← hs, abs_of_pos (by positivity : 0 < (2*π)⁻¹)]
  ring


theorem inverse_limit (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : Integrable (transform μ)) :
    Tendsto (fun ε : ℝ => μ.real (Icc (-ε) ε) / (2*ε))
      (𝓝[>] 0) (𝓝 (inverseDensity μ 0)) := by
  have hc := inverse_continuous μ h
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0:ℝ) 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hm := hd.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have t := (hd.sub hm).tendsto_slope_zero_right.div_const 2
  simp only [Pi.sub_apply,Pi.neg_apply,Function.comp_apply, zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul,
    mul_neg, mul_one, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [inverse_interval μ h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -ε ≤ ε),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-ε) 0)
      (hc.intervalIntegrable 0 ε), intervalIntegral.integral_symm (-ε) 0]
  ring

variable {k : ℕ} (S : Spectrum k) (e : OrthonormalBasis (Index S) ℝ (Space S))
  (s : ℝ) (i : Fin k)

theorem density_identification (hs : ∀ j, s ≠ S.lam j) :
    inverseDensity (weighted S e s i) 0 = L₀ S * deriv (cumulative S i) s := by
  let := weighted_noAtoms S e s i
  exact tendsto_nhds_unique (inverse_limit _ (transform_integrable S s i e hs))
    (weighted_limit S e s i hs)

include e in
/-- Equation (5) for the continuous representative of the directional density. -/
theorem theorem3 (hs : ∀ j, s ≠ S.lam j) :
    deriv (cumulative S i) s = shape S i / (π * L₀ S) *
      ∫ t in Ioi (0:ℝ), ((b t (d S s i))⁻¹ *
        ∏ j, b t (d S s j) ^ (-(shape S j:ℂ))).re := by
  have h := density_identification S e s i hs
  rw [inverse_zero _ (transform_integrable S s i e hs)] at h
  simp only [weighted_transform, productFormula, mul_assoc, Complex.re_ofReal_mul,
    integral_const_mul] at h
  have hl := L₀_pos S
  apply mul_left_cancel₀ hl.ne'
  rw [← h]
  field_simp


alias conditional_interval := weighted_interval
alias density_origin := density_identification

theorem equation5 (hs : ∀ j, s ≠ S.lam j) :
    deriv (cumulative S i) s = shape S i / (π * L₀ S) *
      ∫ t in Ioi (0:ℝ), ((b t (d S s i))⁻¹ *
        ∏ j, b t (d S s j) ^ (-(shape S j:ℂ))).re := by
  exact theorem3 S (EuclideanSpace.basisFun (Index S) ℝ) s i hs

end HGM.Fourier
