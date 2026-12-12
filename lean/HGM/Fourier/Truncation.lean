module

public import HGM.Fourier.Inversion

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory HGM.Normal Set
open scoped Real
namespace HGM.Fourier

variable {k : ℕ} (S : Spectrum k) (s : ℝ) (i : Fin k) {ε T : ℝ}

/-- The real integrand in (5), before multiplication by aᵢ/(π L₀). -/
def eq5Integrand (t : ℝ) : ℝ :=
  ((b t (d S s i))⁻¹ * ∏ j, b t (d S s j) ^ (-(shape S j:ℂ))).re

private lemma scaled_bound (t : ℝ) :
    shape S i * ‖eq5Integrand S s i t‖ ≤ ‖productFormula S s i t‖ := by
  have h := Complex.abs_re_le_norm (productFormula S s i t)
  rw [productFormula, mul_assoc, Complex.re_ofReal_mul, abs_mul,
    abs_of_pos (shape_pos S i)] at h
  rw [Real.norm_eq_abs, productFormula, mul_assoc]
  exact h

theorem small_interval_bound (hε : 0 < ε) :
    |∫ t in Icc 0 ε, eq5Integrand S s i t| ≤ ε := by
  have hb (t : ℝ) : ‖eq5Integrand S s i t‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (shape_pos S i)
    rw [mul_one]
    exact (scaled_bound S s i t).trans (product_bound S s i t)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    (ae_of_all _ hb)).trans_eq ?_
  simp [measureReal_def, Real.volume_Icc, hε.le]

theorem tail_bound (hs : ∀ j, s ≠ S.lam j) (hT : 0 < T) :
    |∫ t in Ici T, eq5Integrand S s i t| ≤
      T ^ (-A S) / (A S * |d S s i|) * ∏ j, |d S s j| ^ (-shape S j) := by
  have ha : -A S - 1 < -1 := by linarith [A_pos S]
  let C := |d S s i|⁻¹ * ∏ j, |d S s j| ^ (-shape S j)
  rw [integral_Ici_eq_integral_Ioi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt ha hT).const_mul C) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := hT.trans ht
    apply le_of_mul_le_mul_left _ (shape_pos S i)
    refine (scaled_bound S s i t).trans ((product_decay S s i hs hp.ne').trans_eq ?_)
    simp only [abs_of_pos hp, decayCoeff, C, mul_assoc]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hT, sub_add_cancel]
    unfold C
    simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
    ring

private lemma split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Ioi a)) :
    (∫ t in Ioi a, f t) = (∫ t in Icc a b, f t) + ∫ t in Ioi b, f t := by
  rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hab))]

/-- Corollary 3 at fixed s. Only the two omitted frequency intervals are estimated. -/
theorem corollary3 (hs : ∀ j, s ≠ S.lam j) (hε : 0 < ε) (hεT : ε ≤ T) :
    |deriv (cumulative S i) s - shape S i / (π * L₀ S) *
      (∫ t in Icc ε T, eq5Integrand S s i t)| ≤
    shape S i / (π * L₀ S) * (ε +
      T ^ (-A S) / (A S * |d S s i|) * ∏ j, |d S s j| ^ (-shape S j)) := by
  have hi : IntegrableOn (eq5Integrand S s i) (Ioi 0) := eq5_integrable S s i hs
  have he : deriv (cumulative S i) s = shape S i / (π * L₀ S) *
      ∫ t in Ioi 0, eq5Integrand S s i t := equation5 S s i hs
  have hc := div_pos (shape_pos S i) (mul_pos Real.pi_pos (L₀_pos S))
  have ht := tail_bound S s i hs (hε.trans_le hεT)
  rw [integral_Ici_eq_integral_Ioi] at ht
  rw [he, ← mul_sub, abs_mul, abs_of_pos hc, split hε.le hi,
    split hεT (hi.mono_set (Ioi_subset_Ioi hε.le)), add_sub_assoc,
    add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (small_interval_bound S s i hε) ht)) hc.le

end HGM.Fourier
