module

public import HGM.Fourier.Transform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory Complex HGM.Normal Set
namespace HGM.Fourier

variable {k : ℕ} (S : Spectrum k) (s : ℝ) (i : Fin k)

def A := ∑ j, shape S j

theorem A_pos : 0 < A S :=
  Finset.sum_pos (fun j _ => shape_pos S j) ⟨⟨0, by have := S.two_le; omega⟩, Finset.mem_univ _⟩

theorem d_ne (hs : ∀ j, s ≠ S.lam j) : d S s i ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (hs i)) (L₀_pos S).ne'

theorem b_lower (t u : ℝ) : max 1 |t * u| ≤ ‖b t u‖ := by
  apply max_le
  · simpa using abs_re_le_norm (b t u)
  · simpa [b] using abs_im_le_norm (b t u)

theorem continuous_productFormula : Continuous (productFormula S s i) := by
  have hb (j : Fin k) : Continuous (fun t => b t (d S s j)) := by unfold b; fun_prop
  have hn (t : ℝ) : b t (d S s i) ≠ 0 := fun h => by simpa [h] using b_re t (d S s i)
  apply Continuous.mul (continuous_const.mul ((hb i).inv₀ hn))
  apply continuous_finsetProd
  intro j _
  exact (hb j).cpow continuous_const fun t => mem_slitPlane_iff.mpr (.inl (by simp))

private lemma bound (t : ℝ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j)
    (hle : ∀ j, r j ≤ ‖b t (d S s j)‖) :
    ‖productFormula S s i t‖ ≤ shape S i * (r i)⁻¹ * ∏ j, r j ^ (-shape S j) := by
  simp only [productFormula, norm_mul, norm_inv, norm_prod, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (shape_pos S i), ← ofReal_neg, norm_cpow_real]
  apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (shape_pos S i).le (inv_nonneg.mpr (hr i).le))
  · apply mul_le_mul_of_nonneg_left _ (shape_pos S i).le
    simpa only [one_div] using one_div_le_one_div_of_le (hr i) (hle i)
  · exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      fun j _ => Real.rpow_le_rpow_of_nonpos (hr j) (hle j) (neg_nonpos.mpr (shape_pos S j).le)

theorem product_bound (t : ℝ) : ‖productFormula S s i t‖ ≤ shape S i := by
  simpa using bound S s i t (fun _ => 1) (fun _ => one_pos)
    (fun j => (le_max_left _ _).trans (b_lower t (d S s j)))

def decayCoeff := shape S i * |d S s i|⁻¹ * ∏ j, |d S s j| ^ (-shape S j)

theorem product_decay (hs : ∀ j, s ≠ S.lam j) {t : ℝ} (ht : t ≠ 0) :
    ‖productFormula S s i t‖ ≤ decayCoeff S s i * |t| ^ (-A S - 1) := by
  have hp := abs_pos.mpr ht
  refine (bound S s i t (fun j => |t * d S s j|)
    (fun j => abs_pos.mpr (mul_ne_zero ht (d_ne S s j hs)))
    (fun j => (le_max_right _ _).trans (b_lower t (d S s j)))).trans_eq ?_
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Finset.prod_mul_distrib,
    mul_inv_rev, decayCoeff, ← Real.rpow_sum_of_pos hp, Finset.sum_neg_distrib, A,
    Real.rpow_sub hp, Real.rpow_one, div_eq_mul_inv]
  ring

theorem product_integrable (hs : ∀ j, s ≠ S.lam j) :
    Integrable (productFormula S s i) := by
  have he : -A S - 1 < -1 := by linarith [A_pos S]
  have h := (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (decayCoeff S s i)
  have hm := (continuous_productFormula S s i).aestronglyMeasurable (μ := volume)
  have right : IntegrableOn (productFormula S s i) (Ioi 1) := by
    apply Integrable.mono' h hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    simpa [abs_of_pos hp] using product_decay S s i hs hp.ne'
  have left : IntegrableOn (productFormula S s i) (Iio (-1)) := by
    have hi := ((integrable_indicator_iff measurableSet_Ioi).mpr h).comp_neg
    apply Integrable.mono' hi.integrableOn hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have hn : t < -1 := ht
    have hn' : t < 0 := by linarith
    have hy : -t ∈ Ioi (1:ℝ) := by rw [mem_Ioi]; linarith
    simpa [Function.comp_def, indicator_of_mem hy, abs_of_neg hn'] using
      product_decay S s i hs hn'.ne
  have mid : IntegrableOn (productFormula S s i) (Icc (-1) 1) := (continuous_productFormula S s i).integrableOn_Icc (a := -1) (b := 1)
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases hl : x < -1
    · exact .inl (.inl hl)
    by_cases hr : 1 < x
    · exact .inr hr
    exact .inl (.inr ⟨le_of_not_gt hl, le_of_not_gt hr⟩)]
  exact integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨left, mid⟩, right⟩

theorem transform_integrable (e : OrthonormalBasis (Index S) ℝ (Space S))
    (hs : ∀ j, s ≠ S.lam j) : Integrable (transform (weighted S e s i)) := by
  rw [show transform (weighted S e s i) = productFormula S s i from
    funext (weighted_transform S e s i)]
  exact product_integrable S s i hs

/-- Absolute convergence of the real integrand in (5), without its prefactor. -/
theorem eq5_integrable (hs : ∀ j, s ≠ S.lam j) :
    IntegrableOn (fun t : ℝ => ((b t (d S s i))⁻¹ *
      ∏ j, b t (d S s j) ^ (-(shape S j:ℂ))).re) (Ioi 0) := by
  have hn := ofReal_ne_zero.mpr (shape_pos S i).ne'
  have h := ((product_integrable S s i hs).const_mul (shape S i : ℂ)⁻¹).re
  simpa only [productFormula, mul_assoc, inv_mul_cancel_left₀ hn] using!
    h.integrableOn (s := Ioi 0)

end HGM.Fourier
