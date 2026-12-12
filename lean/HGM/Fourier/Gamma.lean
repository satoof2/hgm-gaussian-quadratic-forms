module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology
namespace HGM.Fourier

variable {a : ℝ}

private lemma real_mgf (ha : 0 < a) {r : ℝ} (hr : r < 1) :
    mgf id (gammaMeasure a 1) r = (1 - r) ^ (-a) := by
  have hp := sub_pos.mpr hr
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [mgf, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one _),
    smul_eq_mul, id_eq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0:ℝ)) (by
        intro y hy
        simp [gammaPDFReal, show ¬ 0 ≤ y from hy]),
      ← restrict_Ioi_eq_restrict_Ici]
  calc
    _ = (1 / Real.Gamma a) * ∫ x : ℝ in Ioi 0,
          x ^ (a - 1) * Real.exp (-((1-r)*x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [gammaPDFReal, ite_eq_left (le_of_lt (mem_Ioi.mp hx)), Real.one_rpow,
        mul_assoc, ← Real.exp_add]
      ring_nf
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hp, one_div (1-r),
        Real.inv_rpow hp.le, Real.rpow_neg hp.le]
      field_simp

private lemma domain (ha : 0 < a) :
    Iio (1:ℝ) ⊆ interior (integrableExpSet id (gammaMeasure a 1)) := by
  apply interior_maximal _ isOpen_Iio
  intro r hr
  change r < 1 at hr
  change Integrable _ _
  by_contra h
  have he := real_mgf ha hr
  rw [mgf, integral_undef h] at he
  exact (Real.rpow_pos_of_pos (sub_pos.mpr hr) (-a)).ne he

private lemma branch {z : ℂ} (hz : z.re < 1) : 1 - z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (by simpa using sub_pos.mpr hz))

/-- Principal power on the half-plane where the gamma MGF converges. -/
theorem gamma_complexMGF (ha : 0 < a) :
    EqOn (complexMGF id (gammaMeasure a 1)) (fun z : ℂ => (1-z) ^ (-(a:ℂ)))
      {z | z.re < 1} := by
  have ho : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
  have h : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure a 1)) {z | z.re < 1} :=
    fun _ hz => analyticOnNhd_complexMGF _ (domain ha hz)
  refine h.eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd ?_ ho)
    ((convex_Iio (1:ℝ)).linear_preimage reLm).isPreconnected
    (z₀ := ((0:ℝ):ℂ)) (by simp) ?_
  · intro z hz
    exact (((hasDerivAt_id' z).const_sub 1).cpow_const (c := -(a:ℂ))
      (branch hz)).differentiableAt.differentiableWithinAt
  · have hr : ∃ᶠ r : ℝ in 𝓝[≠] 0, r < 1 :=
      ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).frequently
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨xs, ht, hx⟩ := hr
    refine ⟨fun n => xs n, ?_, fun n => ?_⟩
    · rw [tendsto_nhdsWithin_iff] at ht ⊢
      exact ⟨tendsto_ofReal_iff.mpr ht.1, by simpa using ht.2⟩
    · rw [complexMGF_ofReal, real_mgf ha (hx n), ofReal_cpow (sub_pos.mpr (hx n)).le]
      simp

variable (t d : ℝ)

def b : ℂ := 1 + I * t * d
def kernel (v : ℝ) : ℂ := exp (-(I * t * d) * v)

@[simp] theorem b_re : (b t d).re = 1 := by simp [b]

private lemma freq : (-(I * t * d)).re < 1 := by simp

theorem gamma_transform (ha : 0 < a) :
    (∫ v, kernel t d v ∂gammaMeasure a 1) = b t d ^ (-(a:ℂ)) := by
  simpa only [complexMGF, id_eq, sub_neg_eq_add, b, kernel] using
    gamma_complexMGF ha (show -(I * t * d) ∈ {z : ℂ | z.re < 1} from freq t d)

theorem gamma_weighted (ha : 0 < a) :
    (∫ v, (v:ℂ) * kernel t d v ∂gammaMeasure a 1) =
      (a:ℂ) * b t d ^ (-(a:ℂ) - 1) := by
  have h := hasDerivAt_complexMGF (z := -(I * t * d)) (domain ha (freq t d))
  have he : complexMGF id (gammaMeasure a 1) =ᶠ[𝓝 (-(I * t * d))]
      fun z : ℂ => (1-z) ^ (-(a:ℂ)) :=
    (isOpen_lt continuous_re (continuous_const (y := (1:ℝ)))).eventually_mem
      (freq t d) |>.mono fun _ hz => gamma_complexMGF ha hz
  have hd := (((hasDerivAt_id' (-(I * t * d))).const_sub 1).cpow_const
    (c := -(a:ℂ)) (branch (freq t d))).congr_of_eventuallyEq he
  simpa [kernel, b] using h.unique hd

private lemma power_ne (c : ℂ) : b t d ^ c ≠ 0 := by
  apply cpow_ne_zero_iff.mpr
  exact .inl fun h => by simpa [h] using b_re t d

theorem gamma_integrable (ha : 0 < a) :
    Integrable (kernel t d) (gammaMeasure a 1) := by
  by_contra h
  exact power_ne t d _ ((gamma_transform t d ha).symm.trans (integral_undef h))

theorem gamma_weighted_integrable (ha : 0 < a) :
    Integrable (fun v : ℝ => (v:ℂ) * kernel t d v) (gammaMeasure a 1) := by
  by_contra h
  exact mul_ne_zero (ofReal_ne_zero.mpr ha.ne') (power_ne t d _)
    ((gamma_weighted t d ha).symm.trans (integral_undef h))

theorem gamma_mass (ha : 0 < a) :
    (∫ _ : ℝ, (1:ℂ) ∂gammaMeasure a 1) = 1 := by
  simpa [kernel, b] using gamma_transform 0 0 ha

theorem gamma_mean (ha : 0 < a) :
    (∫ v, (v:ℂ) ∂gammaMeasure a 1) = (a:ℂ) := by
  simpa [kernel, b] using gamma_weighted 0 0 ha

end HGM.Fourier
