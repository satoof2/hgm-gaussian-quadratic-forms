module

public import HGM.Fourier.Transform
public import HGM.Regularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HGM.Reference.BivariateInversion

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (A B : Ω → ℝ)

/-- A and B denote the centered observations X − x and Y − y. -/
def G (u v : ℝ) : ℂ := ∫ z, Complex.exp (↑(u * A z + v * B z) * Complex.I) ∂μ

variable {μ A B}

private theorem phase_int {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun z => Complex.exp (↑(f z) * Complex.I)) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le

theorem real_G (ha : Measurable A) (hb : Measurable B) (u v : ℝ) :
    (G μ A B u v).re = ∫ z, cos (u * A z + v * B z) ∂μ := by
  have h := integral_re (phase_int (μ := μ) (f := fun z => u * A z + v * B z) (by fun_prop))
  simpa only [G, RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using h.symm

theorem imag_G (ha : Measurable A) (hb : Measurable B) (u v : ℝ) :
    (G μ A B u v).im = ∫ z, sin (u * A z + v * B z) ∂μ := by
  have h := integral_im (phase_int (μ := μ) (f := fun z => u * A z + v * B z) (by fun_prop))
  simpa only [G, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im] using h.symm

private theorem cos_int {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun z => cos (f z)) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using abs_cos_le_one (f z)

theorem cross_numerator (ha : Measurable A) (hb : Measurable B) (u v : ℝ) :
    (G μ A B u (-v) - G μ A B u v).re =
      2 * ∫ z, sin (u * A z) * sin (v * B z) ∂μ := by
  rw [Complex.sub_re, real_G ha hb, real_G ha hb, ← integral_sub
    (cos_int (by fun_prop)) (cos_int (by fun_prop)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [neg_mul, ← sub_eq_add_neg, cos_sub, cos_add]
  ring

/-- The denominator here excludes the normalizing constant 2π². -/
def cross (μ : Measure Ω) (A B : Ω → ℝ) (u v : ℝ) :=
  (G μ A B u (-v) - G μ A B u v).re / (u * v)

theorem cross_eq (ha : Measurable A) (hb : Measurable B) (u v : ℝ) :
    cross μ A B u v = 2 * ∫ z, sin (u * A z) / u * (sin (v * B z) / v) ∂μ := by
  simp_rw [cross, cross_numerator ha hb, div_mul_div_comm, integral_div, mul_div_assoc]

/-- The sole scalar Fourier input to the inversion step. -/
def Si (r : ℝ) := ∫ t in (0 : ℝ)..r, sinc t

def DirichletLimit : Prop := Tendsto Si atTop (𝓝 (π / 2))

private theorem Si_neg (r : ℝ) : Si (-r) = -Si r := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) sinc
  rw [neg_zero, intervalIntegral.integral_symm 0 (-r)] at h
  simpa [Si, sinc_neg] using (congrArg Neg.neg h.symm)

private theorem Si_bounded (hd : DirichletLimit) : ∃ C, ∀ r, |Si r| ≤ C := by
  unfold DirichletLimit at hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.abs.eventually
    (gt_mem_nhds (lt_add_one |π / 2|)))
  refine ⟨max N (|π / 2| + 1), fun r => ?_⟩
  have he : |Si r| = |Si (|r|)| := by
    rcases le_total 0 r with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Si_neg, abs_neg]
  rw [he]
  by_cases h : N ≤ |r|
  · exact le_max_of_le_right (hN _ h).le
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := sinc) (a := 0) (b := |r|) (C := 1)
    (fun t _ => by simpa only [Real.norm_eq_abs] using abs_sinc_le_one t)
  exact le_max_of_le_left (le_trans (by simpa [Si] using hb : |Si (|r|)| ≤ |r|) (le_of_not_ge h))

private theorem Si_cont : Continuous Si :=
  intervalIntegral.continuous_primitive (fun _ _ => continuous_sinc.intervalIntegrable _ _) _

private def cut (T a : ℝ) := Si (a * T) / π

private theorem cut_lim (hd : DirichletLimit) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun T => cut T a) atTop (𝓝 (1/2 - if a ≤ 0 then 1 else 0)) := by
  unfold DirichletLimit at hd
  rcases ha.lt_or_gt with h|h
  · have ht := ((hd.comp (tendsto_id.const_mul_atTop (neg_pos.mpr h))).neg).div_const π
    simp only [Function.comp_def, id_eq, neg_mul, Si_neg, neg_neg] at ht
    rw [ite_eq_left h.le, show (1:ℝ)/2-1 = -(π/2)/π by field_simp; ring]
    exact ht
  · rw [ite_eq_right h.not_ge, sub_zero, show (1:ℝ)/2 = (π/2)/π by field_simp]
    exact (hd.comp (tendsto_id.const_mul_atTop h)).div_const π

private theorem sin_bound (t a : ℝ) : |sin (t*a) / t| ≤ |a| := by
  by_cases h : t = 0
  · simp [h]
  rw [abs_div, div_le_iff₀ (abs_pos.mpr h), mul_comm, ← abs_mul]
  exact abs_sin_le_abs

private theorem cut_integral {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    (∫ t in Ioc 0 T, sin (t*a) / t) / π = cut T a := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := T) sinc a
  rw [zero_mul, mul_comm T a, smul_eq_mul, intervalIntegral.integral_of_le hT,
    ← integral_const_mul] at h
  unfold cut Si
  rw [← h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  by_cases ha : a = 0
  · simp [ha]
  have ht' := ht.1.ne'
  dsimp only
  rw [sinc_of_ne_zero (mul_ne_zero ht' ha)]
  field_simp

private def low (A : Ω → ℝ) (z : Ω) : ℝ := if A z ≤ 0 then 1 else 0

private theorem low_int (ha : Measurable A) : Integrable (low A) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).indicator (measurableSet_le ha measurable_const)

omit [IsProbabilityMeasure μ] in
private theorem low_mean (ha : Measurable A) :
    (∫ z, low A z ∂μ) = μ.real {z | A z ≤ 0} :=
  integral_indicator_one (measurableSet_le ha measurable_const)

/-- Marginal inversion at a continuity point. Interchange only on bounded intervals. -/
theorem marginal (hd : DirichletLimit) (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable A μ) (h0 : ∀ᵐ z ∂μ, A z ≠ 0) :
    Tendsto (fun T => 1/2 - ∫ u in Ioc 0 T, (G μ A B u 0).im / (π*u))
      atTop (𝓝 (μ.real {z | A z ≤ 0})) := by
  obtain ⟨C,hC⟩ := Si_bounded hd
  have hl : Tendsto (fun T => ∫ z, cut T (A z) ∂μ) atTop
      (𝓝 (∫ z, 1/2 - low A z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C / π)
      (.of_forall fun T => ?_) (.of_forall fun T => ae_of_all _ fun z => ?_)
      (integrable_const _) (h0.mono fun z hz => cut_lim hd hz)
    · exact ((Si_cont.measurable.comp (ha.mul measurable_const)).div_const π).aestronglyMeasurable
    · rw [Real.norm_eq_abs, cut, abs_div, abs_of_pos pi_pos]
      exact div_le_div_of_nonneg_right (hC _) pi_pos.le
  rw [integral_sub (integrable_const _) (low_int ha), low_mean ha,
    integral_const, probReal_univ, one_smul] at hl
  have ht := hl.const_sub (1/2 : ℝ)
  rw [sub_sub_cancel] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hs : Integrable (fun p : Ω × ℝ => sin (p.2*A p.1) / p.2)
      (μ.prod (volume.restrict (Ioc 0 T))) := by
    apply (hi.abs.comp_fst _).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using sin_bound p.2 (A p.1)
  simp only [← cut_integral hT, integral_div, integral_integral_swap
    (f := fun z u => sin (u*A z) / u) hs, imag_G ha hb, zero_mul, add_zero]
  rw [← integral_div π]
  simp only [div_div, mul_comm π]

theorem marginal_y (hd : DirichletLimit) (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable B μ) (h0 : ∀ᵐ z ∂μ, B z ≠ 0) :
    Tendsto (fun T => 1/2 - ∫ v in Ioc 0 T, (G μ A B 0 v).im / (π*v))
      atTop (𝓝 (μ.real {z | B z ≤ 0})) := by
  simpa only [imag_G ha hb, imag_G hb ha, zero_mul, zero_add, add_zero]
    using marginal hd hb ha hi h0

private theorem finite_square (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable (fun z => A z * B z) μ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, cut T (A z) * cut T (B z) ∂μ) =
    ∫ p in Ioc (0:ℝ) T ×ˢ Ioc (0:ℝ) T,
      (G μ A B p.1 (-p.2) - G μ A B p.1 p.2).re / (2 * π^2 * p.1 * p.2) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let f := fun z (p : ℝ × ℝ) => sin (p.1*A z) / p.1 * (sin (p.2*B z) / p.2)
  have hf : Integrable (Function.uncurry f) (μ.prod (ν.prod ν)) := by
    apply (hi.abs.comp_fst _).mono' (Measurable.aestronglyMeasurable (by
      unfold Function.uncurry f
      fun_prop))
    filter_upwards with p
    simp only [Function.uncurry, f, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (sin_bound _ _) (sin_bound _ _) (abs_nonneg _) (abs_nonneg _)
  have he (z : Ω) : cut T (A z) * cut T (B z) =
      (∫ p, f z p ∂ν.prod ν) / π^2 := by
    rw [← cut_integral hT, ← cut_integral hT, div_mul_div_comm, sq]
    unfold f
    rw [integral_prod_mul (fun u => sin (u*A z) / u) (fun v => sin (v*B z) / v)]
  simp_rw [he]
  rw [integral_div, integral_integral_swap hf, ← integral_div, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  apply integral_congr_ae
  filter_upwards with p
  have hc := cross_eq (μ := μ) ha hb p.1 p.2
  unfold cross at hc
  change (∫ z, f z p ∂μ) / π^2 = _
  rw [show (∫ z, f z p ∂μ) = _ from (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans hc.symm)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Positive quadrant inversion, taking (0,T]² before T tends to infinity.
The two almost-everywhere hypotheses exclude mass on the threshold lines. -/
theorem joint (hd : DirichletLimit) (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable (fun z => A z * B z) μ)
    (ha0 : ∀ᵐ z ∂μ, A z ≠ 0) (hb0 : ∀ᵐ z ∂μ, B z ≠ 0) :
    Tendsto (fun T => (μ.real {z | A z ≤ 0} + μ.real {z | B z ≤ 0})/2 - 1/4 +
      ∫ p in Ioc (0:ℝ) T ×ˢ Ioc (0:ℝ) T,
        (G μ A B p.1 (-p.2) - G μ A B p.1 p.2).re / (2 * π^2 * p.1 * p.2))
      atTop (𝓝 (μ.real {z | A z ≤ 0 ∧ B z ≤ 0})) := by
  obtain ⟨C,hC⟩ := Si_bounded hd
  have hm (T : ℝ) {U : Ω → ℝ} (hu : Measurable U) : Measurable (fun z => cut T (U z)) :=
    (Si_cont.measurable.comp (hu.mul measurable_const)).div_const π
  have hc (T a : ℝ) : |cut T a| ≤ C / π := by
    rw [cut, abs_div, abs_of_pos pi_pos]
    exact div_le_div_of_nonneg_right (hC _) pi_pos.le
  have hl : Tendsto (fun T => ∫ z, cut T (A z) * cut T (B z) ∂μ) atTop
      (𝓝 (∫ z, (1/2 - low A z) * (1/2 - low B z) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C / π) * (C / π))
      (.of_forall fun T => ((hm T ha).mul (hm T hb)).aestronglyMeasurable)
      (.of_forall fun T => ae_of_all _ fun z => ?_)
      (integrable_const _) ((ha0.and hb0).mono fun z hz =>
        (cut_lim hd hz.1).mul (cut_lim hd hz.2))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hc _ _) (hc _ _) (abs_nonneg _) ((abs_nonneg _).trans (hc T (A z)))
  let D := {z | A z ≤ 0 ∧ B z ≤ 0}
  have hmD : MeasurableSet D := (measurableSet_le ha measurable_const).inter
    (measurableSet_le hb measurable_const)
  have he (z : Ω) : (1/2 - low A z) * (1/2 - low B z) =
      D.indicator (1 : Ω → ℝ) z - (low A z + low B z)/2 + 1/4 := by
    simp only [D, Set.indicator, low, Pi.one_apply, mem_ofPred_eq]
    split_ifs <;> norm_num <;> tauto
  have h1 : Integrable (D.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hmD
  have h2 : Integrable (fun z => (low A z + low B z) / 2) μ :=
    ((low_int (μ := μ) ha).add (low_int hb)).div_const 2
  simp_rw [he] at hl
  rw [integral_add (f := fun z => D.indicator (1 : Ω → ℝ) z - (low A z + low B z)/2) (h1.sub h2) (integrable_const _), integral_sub h1 h2,
    integral_indicator_one hmD, integral_div, integral_add (low_int ha) (low_int hb),
    low_mean ha, low_mean hb, integral_const, probReal_univ, one_smul] at hl
  have ht := hl.const_add ((μ.real {z | A z ≤ 0} + μ.real {z | B z ≤ 0})/2 - 1/4)
  rw [show ∀ x y : ℝ, x/2 - 1/4 + (y - x/2 + 1/4) = y by intros; ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [← finite_square ha hb hi hT]

private theorem sine_lim (a : ℝ) :
    Tendsto (fun t => sin (t*a) / t) (𝓝[>] 0) (𝓝 a) := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const a).sin.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h

/-- The two expected values specialize to E[X] − x and E[Y] − y. -/
theorem marginal_limits (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable A μ) (hj : Integrable B μ) :
    Tendsto (fun u => (G μ A B u 0).im / u) (𝓝[>] 0) (𝓝 (∫ z, A z ∂μ)) ∧
    Tendsto (fun v => (G μ A B 0 v).im / v) (𝓝[>] 0) (𝓝 (∫ z, B z ∂μ)) := by
  have hl {U : Ω → ℝ} (hu : Measurable U) (hiu : Integrable U μ) :
      Tendsto (fun t => ∫ z, sin (t*U z) / t ∂μ) (𝓝[>] 0) (𝓝 (∫ z, U z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |U z|)
      (.of_forall fun t => Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t => ae_of_all _ fun z => ?_) hiu.abs
      (ae_of_all _ fun z => sine_lim (U z))
    simpa only [Real.norm_eq_abs] using sin_bound t (U z)
  simpa only [imag_G ha hb, zero_mul, zero_add, add_zero, integral_div] using
    And.intro (hl ha hi) (hl hb hj)

/-- Simultaneous approach within the positive quadrant, without an aspect ratio restriction. -/
theorem origin (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable (fun z => A z * B z) μ) :
    Tendsto (fun p : ℝ × ℝ => cross μ A B p.1 p.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (2 * ∫ z, A z * B z ∂μ)) := by
  simp_rw [cross_eq ha hb]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |A z * B z|)
    (.of_forall fun p => Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun p => ae_of_all _ fun z => ?_) hi.abs
    (ae_of_all _ fun z => ((sine_lim (A z)).comp tendsto_fst).mul
      ((sine_lim (B z)).comp tendsto_snd))
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (sin_bound _ _) (sin_bound _ _) (abs_nonneg _) (abs_nonneg _)

private theorem diff_G (ha : Measurable A) (hb : Measurable B) (hi : Integrable B μ)
    (u : ℝ) : DifferentiableAt ℝ (G μ A B u) 0 := by
  let f := fun (v : ℝ) z => Complex.exp (↑(u*A z + v*B z) * Complex.I)
  let g := fun v z => f v z * (↑(B z) * Complex.I)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (x₀ := 0) (s := univ) (bound := fun z => |B z|)
    univ_mem (.of_forall fun v => by unfold f; fun_prop)
    (phase_int (by fun_prop)) (by unfold g f; fun_prop) ?_ hi.abs ?_).2.differentiableAt
  · filter_upwards with z
    intro v _
    simp only [g, f, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, one_mul, le_refl]
  · filter_upwards with z
    intro v _
    have h := ((hasDerivAt_id' v).mul_const (B z)).const_add (u*A z)
    simpa [g, f] using (h.ofReal_comp.mul_const Complex.I).cexp

theorem axis_v (ha : Measurable A) (hb : Measurable B) (hi : Integrable B μ) (u : ℝ) :
    Tendsto (cross μ A B u) (𝓝[>] 0)
      (𝓝 (-2 * (deriv (G μ A B u) 0).re / u)) := by
  have hd := (diff_G ha hb hi u).hasDerivAt
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).neg
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_neg_of_pos ht
  have hl := Complex.continuous_re.continuousAt.tendsto.comp
    (hd.tendsto_slope_zero_left.comp hn)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hd.tendsto_slope_zero_right
  have ht := ((hl.add hr).neg).div_const u
  rw [show ∀ x : ℝ, -(x + x) = -2 * x by intros; ring] at ht
  apply ht.congr'
  filter_upwards with v
  simp only [Function.comp_def, zero_add, Complex.smul_re, smul_eq_mul, Complex.sub_re,
    cross, div_eq_mul_inv, mul_inv_rev]
  ring

theorem axis_u (ha : Measurable A) (hb : Measurable B) (hi : Integrable A μ) (v : ℝ) :
    Tendsto (fun u => cross μ A B u v) (𝓝[>] 0)
      (𝓝 (-2 * (deriv (fun u => G μ A B u v) 0).re / v)) := by
  have he : (fun u => G μ A B u v) = G μ B A v := by
    funext u
    simp only [G, add_comm (u * _) (v * _)]
  rw [he]
  apply (axis_v hb ha hi v).congr'
  filter_upwards with u
  simp_rw [cross_eq ha hb, cross_eq hb ha, mul_comm (sin (v * _) / v)]

theorem centered_mean (hi : Integrable A μ) (x : ℝ) :
    (∫ z, A z - x ∂μ) = (∫ z, A z ∂μ) - x := by
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]

section Model
open HGM.Normal HGM.Fourier ProbabilityTheory
variable {k : ℕ} (S : Spectrum k) (e : OrthonormalBasis (Index S) ℝ (Space S))
  (x y u v : ℝ)

/-- Gaussian sample with positive weights and multiplicities given by S. -/
def centered := G (standard (Index S)) (fun z => X S e z - x) (fun z => Y S e z - y)

def freq (j : Fin k) := 2 * (u + v * S.lam j)

def logAmp (c d : ℝ) := -(c * log (1 + d^2)) / 4
def phase (c d : ℝ) := c * arctan d / 2

/-- Take the principal logarithm separately for each gamma factor. -/
theorem polar_factor (c d : ℝ) :
    b (-1) d ^ (-((↑(c/2 : ℝ)) : ℂ)) =
      Complex.exp (↑(logAmp c d) + ↑(phase c d) * Complex.I) := by
  have hn : b (-1) d ≠ 0 := fun h => by simpa [h] using b_re (-1) d
  have hi : (b (-1) d).im = -d := by simp [b]
  have hm : ‖b (-1) d‖ = √(1 + d^2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, b_re, hi, neg_sq, one_pow]
  have ha : (b (-1) d).arg = -arctan d := by
    rw [Complex.arg_of_re_nonneg (by rw [b_re]; exact zero_le_one), hi, hm,
      neg_div, arcsin_neg, arctan_eq_arcsin]
  rw [Complex.cpow_def_of_ne_zero hn]
  congr 1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_re, hm, log_sqrt (by positivity : 0 ≤ 1 + d^2),
      Complex.add_re, Complex.I_re, Complex.I_im, logAmp]
    ring
  · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_im, ha, Complex.add_im, Complex.I_im, Complex.I_re, phase]
    ring

private theorem separate :
    centered S e x y u v =
      Complex.exp (↑(-u*x-v*y) * Complex.I) *
        ∏ j, b (-1) (freq S u v j) ^ (-(shape S j : ℂ)) := by
  let f := fun j => kernel (-1) (freq S u v j)
  let h := fun w : Fin k → ℝ => ∏ j, f j (w j)
  have hm : Measurable h := by
    apply Finset.measurable_prod
    intro j _
    unfold f kernel
    fun_prop
  have hp : ∀ j, IsProbabilityMeasure (gammaMeasure (shape S j) 1) :=
    fun j => isProbabilityMeasure_gammaMeasure (shape_pos S j) one_pos
  let := hp
  have he : (∫ w, h w ∂(standard (Index S)).map (fun z i => V S e i z)) =
      ∏ j, b (-1) (freq S u v j) ^ (-(shape S j : ℂ)) := by
    rw [V_joint]
    unfold h
    rw [integral_fintype_prod_eq_prod (μ := fun j => gammaMeasure (shape S j) 1) f]
    exact Finset.prod_congr rfl fun j _ => gamma_transform _ _ (shape_pos S j)
  rw [← he, integral_map (measurable_pi_iff.mpr (measurable_V S e)).aemeasurable
    hm.aestronglyMeasurable, ← integral_const_mul]
  unfold centered G
  apply integral_congr_ae
  filter_upwards with z
  have hs : u * (X S e z - x) + v * (Y S e z - y) =
      -u*x-v*y + ∑ j, freq S u v j * V S e j z := by
    have ht : u * X S e z + v * Y S e z = ∑ j, freq S u v j * V S e j z := by
      rw [X, Y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold freq V
      ring
    rw [← ht]
    ring
  simp only [h, f, kernel, hs, ← Complex.exp_sum, ← Complex.exp_add, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul, add_mul, Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem centered_polar :
    centered S e x y u v = Complex.exp
      (↑(∑ j, logAmp (S.mult j) (freq S u v j)) +
       ↑((∑ j, phase (S.mult j) (freq S u v j)) - u*x - v*y) * Complex.I) := by
  rw [separate]
  simp only [shape, polar_factor, ← Complex.exp_sum, ← Complex.exp_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

private theorem block_L2 (i : Fin k) : MemLp (R S e i) 2 (standard (Index S)) := by
  unfold R
  refine memLp_finsetSum _ (f := fun j z => (e.repr z ⟨i,j⟩)^2) fun j _ => ?_
  have hp : MeasurePreserving (fun z => e.repr z ⟨i,j⟩)
      (standard (Index S)) (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Index S => gaussianReal 0 1) ⟨i,j⟩).comp
      ((coordinates (Index S)).comp (invariant e.repr))
  have h4 : MemLp (fun z => e.repr z ⟨i,j⟩) (↑(4:ℕ) : ENNReal) (standard (Index S)) :=
    (memLp_id_gaussianReal' _ (by simp)).comp_measurePreserving hp
  apply (memLp_two_iff_integrable_sq (hp.measurable.pow_const 2).aestronglyMeasurable).2
  simpa only [Real.norm_eq_abs, show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]
    using h4.integrable_norm_pow'

theorem model_L2 : MemLp (X S e) 2 (standard (Index S)) ∧
    MemLp (Y S e) 2 (standard (Index S)) :=
  ⟨memLp_finsetSum _ (f := R S e) fun i _ => block_L2 S e i,
   memLp_finsetSum _ (f := fun i z => S.lam i * R S e i z) fun i _ =>
     (block_L2 S e i).const_mul _⟩

theorem model_product :
    Integrable (fun z => (X S e z - x) * (Y S e z - y)) (standard (Index S)) :=
  ((model_L2 S e).1.sub (memLp_const x)).integrable_mul
    ((model_L2 S e).2.sub (memLp_const y))

private theorem meas_Y : Measurable (Y S e) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_R S e i)

/-- Both marginal CDFs and the joint CDF of the same Gaussian sample. -/
theorem model_inversion (hd : DirichletLimit) :
    let Fx := (standard (Index S)).real {z | X S e z ≤ x}
    let Fy := (standard (Index S)).real {z | Y S e z ≤ y}
    let g := centered S e x y
    Tendsto (fun T => 1/2 - ∫ u in Ioc 0 T, (g u 0).im / (π*u)) atTop (𝓝 Fx) ∧
    Tendsto (fun T => 1/2 - ∫ v in Ioc 0 T, (g 0 v).im / (π*v)) atTop (𝓝 Fy) ∧
    Tendsto (fun T => (Fx+Fy)/2 - 1/4 + ∫ p in Ioc (0:ℝ) T ×ˢ Ioc (0:ℝ) T,
      (g p.1 (-p.2) - g p.1 p.2).re / (2 * π^2 * p.1 * p.2))
      atTop (𝓝 (F S e x y)) := by
  have ha := (measurable_X S e).sub (measurable_const (a := x))
  have hb := (meas_Y S e).sub (measurable_const (a := y))
  have hx := ((model_L2 S e).1.integrable (by norm_num)).sub (integrable_const x)
  have hy := ((model_L2 S e).2.integrable (by norm_num)).sub (integrable_const y)
  have hn : ∀ᵐ z ∂standard (Index S), X S e z - x ≠ 0 ∧ Y S e z - y ≠ 0 := by
    rw [ae_iff]
    simpa only [not_and_or, not_not, sub_eq_zero, ofPred_or] using threshold_null S e x y
  have hx0 := hn.mono fun _ hz => hz.1
  have hy0 := hn.mono fun _ hz => hz.2
  simpa only [centered, F, event, Pi.sub_apply, sub_nonpos] using!
    And.intro (marginal hd ha hb hx hx0) (And.intro (marginal_y hd ha hb hy hy0)
      (joint hd ha hb (model_product S e x y) hx0 hy0))

/-- The axis and corner values need no scalar inversion hypothesis. -/
theorem model_limits :
    let g := centered S e x y
    let q := fun u v => (g u (-v) - g u v).re / (u*v)
    Tendsto (fun u => (g u 0).im / u) (𝓝[>] 0)
      (𝓝 ((∫ z, X S e z ∂standard (Index S)) - x)) ∧
    Tendsto (fun v => (g 0 v).im / v) (𝓝[>] 0)
      (𝓝 ((∫ z, Y S e z ∂standard (Index S)) - y)) ∧
    (∀ u > 0, Tendsto (q u) (𝓝[>] 0) (𝓝 (-2 * (deriv (g u) 0).re / u))) ∧
    (∀ v > 0, Tendsto (fun u => q u v) (𝓝[>] 0)
      (𝓝 (-2 * (deriv (fun u => g u v) 0).re / v))) ∧
    Tendsto (fun p : ℝ × ℝ => q p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (2 * ∫ z, (X S e z - x) * (Y S e z - y) ∂standard (Index S))) := by
  have ha := (measurable_X S e).sub (measurable_const (a := x))
  have hb := (meas_Y S e).sub (measurable_const (a := y))
  have hx := (model_L2 S e).1.integrable (by norm_num)
  have hy := (model_L2 S e).2.integrable (by norm_num)
  have hi := hx.sub (integrable_const x)
  have hj := hy.sub (integrable_const y)
  have hm := marginal_limits ha hb hi hj
  dsimp only
  rw [← centered_mean hx x, ← centered_mean hy y]
  exact ⟨hm.1, hm.2, fun u _ => axis_v ha hb hj u, fun v _ => axis_u ha hb hi v,
    origin ha hb (model_product S e x y)⟩

end Model
end HGM.Reference.BivariateInversion
