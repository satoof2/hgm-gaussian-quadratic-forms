module

public import HGM.Definitions
public import HGM.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! Weak integration by parts on the entire threshold plane. -/
noncomputable section
open MeasureTheory Set
namespace HGM.Weak

abbrev Plane := ℝ × ℝ

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))

def H (φ : Plane → ℝ) (a : Plane) := ∫ z in Ici a, φ z

def D (φ : Plane → ℝ) (v z : Plane) := fderiv ℝ φ z v

variable {φ : Plane → ℝ}

theorem H_bound (hi : Integrable φ) (a : Plane) : ‖H φ a‖ ≤ ∫ z, ‖φ z‖ :=
  norm_integral_le_integral_norm _ |>.trans
    (setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))

private def quadrant : Plane → ℝ := (Iic (0 : Plane)).indicator (fun _ => 1)
private abbrev L := ContinuousLinearMap.mul ℝ ℝ

private lemma local_quad : LocallyIntegrable quadrant volume :=
  (locallyIntegrable_const _).indicator measurableSet_Iic

private lemma H_conv (φ : Plane → ℝ) : H φ = convolution quadrant φ L volume := by
  funext a
  rw [convolution_eq_swap, H, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  change (Ici a).indicator φ z = quadrant (a - z) * φ z
  have h : a - z ≤ 0 ↔ a ≤ z := by
    change a.1 - z.1 ≤ 0 ∧ a.2 - z.2 ≤ 0 ↔ a.1 ≤ z.1 ∧ a.2 ≤ z.2
    simp
  simp [quadrant, indicator, h]

theorem H_continuous (hc : Continuous φ) (hs : HasCompactSupport φ) : Continuous (H φ) := by
  rw [H_conv]
  exact hs.continuous_convolution_right L local_quad hc

theorem D_test (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (v : Plane) :
    Continuous (D φ v) ∧ HasCompactSupport (D φ v) :=
  ⟨(hc.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hs.fderiv ℝ).comp_left (g := fun f : Plane →L[ℝ] ℝ => f v) rfl⟩

/-- The coordinate vectors give both partial derivatives, and (1, λ) gives the
derivative along the contribution of one chi-square variable. -/
theorem H_deriv (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (a v : Plane) (r : ℝ) :
    HasDerivAt (fun t : ℝ => H φ (a + t • v)) (H (D φ v) (a + r • v)) r := by
  have hline : HasDerivAt (fun t : ℝ => a + t • v) v r := by
    simpa using ((hasDerivAt_id' r).smul_const v).const_add a
  rw [H_conv, H_conv]
  exact (convolution_precompR_apply L local_quad (hs.fderiv ℝ)
    (hc.continuous_fderiv (by simp)) (a + r • v) v) ▸
      (hs.hasFDerivAt_convolution_right L local_quad hc _).comp_hasDerivAt r hline

theorem line_ibp {m : ℕ} (hm : 1 ≤ m) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (a v : Plane) :
    (∫ r in Ioi (0:ℝ), (r - m) * ChiSq.density m r * H φ (a + r • v)) =
      2 * ∫ r in Ioi (0:ℝ), r * ChiSq.density m r * H (D φ v) (a + r • v) := by
  obtain ⟨hd, hk⟩ := D_test hc hs v
  exact ChiSq.ibp (u := fun r => H φ (a + r • v)) (du := fun r => H (D φ v) (a + r • v))
    hm (fun r _ => H_deriv hc hs a v r)
    ((H_continuous hd hk).comp (continuous_const.add (continuous_id'.smul continuous_const))).continuousOn
    (fun _ _ => H_bound (hc.continuous.integrable_of_hasCompactSupport hs) _)
    (fun _ _ => H_bound (hd.integrable_of_hasCompactSupport hk) _)

/-- μ is the law of the two residual sums, independent of the chosen coordinate.
The density of that coordinate is included in the weight q. -/
abbrev joint (μ : Measure Plane) := μ.prod (volume.restrict (Ioi (0:ℝ)))

def total (v : Plane) (w : Plane × ℝ) := w.1 + w.2 • v

def moment (μ : Measure Plane) (v : Plane) (q : ℝ → ℝ) (z : Plane) :=
  ∫ w in {w | total v w ≤ z}, q w.2 ∂joint μ

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {q : ℝ → ℝ}

private lemma lift_weight (hq : IntegrableOn q (Ioi 0)) :
    Integrable (fun w : Plane × ℝ => q w.2) (joint μ) := by
  simpa only [one_mul] using
    (integrable_const (μ := μ) (1:ℝ)).mul_prod hq.integrable

private lemma total_cont (v : Plane) : Continuous (total v) :=
  continuous_fst.add (continuous_snd.smul continuous_const)

/-- Absolute integrability before switching expectation and threshold integration. -/
theorem pairing_integrable (μ : Measure Plane) [IsProbabilityMeasure μ] (v : Plane)
    (hq : IntegrableOn q (Ioi 0)) (hi : Integrable φ) :
    Integrable (fun p : (Plane × ℝ) × Plane =>
      if total v p.1 ≤ p.2 then q p.1.2 * φ p.2 else 0) ((joint μ).prod volume) := by
  have hm : MeasurableSet {p : (Plane × ℝ) × Plane | total v p.1 ≤ p.2} :=
    (isClosed_le ((total_cont v).comp continuous_fst) continuous_snd).measurableSet
  convert ((lift_weight (μ := μ) hq).mul_prod hi).indicator hm using 1
  funext p
  simp [indicator]

theorem pairing (μ : Measure Plane) [IsProbabilityMeasure μ] (v : Plane)
    (hq : IntegrableOn q (Ioi 0)) (hi : Integrable φ) :
    (∫ z, moment μ v q z * φ z) =
      ∫ a, ∫ r in Ioi (0:ℝ), q r * H φ (a + r • v) ∂volume ∂μ := by
  let f := fun (w : Plane × ℝ) (z : Plane) => if total v w ≤ z then q w.2 * φ z else 0
  have hf : Integrable (Function.uncurry f) ((joint μ).prod volume) :=
    pairing_integrable μ v hq hi
  have hinner (w : Plane × ℝ) : (∫ z, f w z) = q w.2 * H φ (total v w) := by
    rw [H, ← integral_indicator measurableSet_Ici, ← integral_const_mul]
    simp [f, indicator]
  have hw : Integrable (fun w => q w.2 * H φ (total v w)) (joint μ) := by
    simpa only [Function.uncurry_apply_pair, hinner] using hf.integral_prod_left
  refine Eq.trans ?_ (integral_prod _ hw)
  simp_rw [← hinner]
  rw [integral_integral_swap hf]
  apply integral_congr_ae
  filter_upwards with z
  have hm : MeasurableSet {w | total v w ≤ z} :=
    (isClosed_le (total_cont v) continuous_const).measurableSet
  rw [moment, ← integral_indicator hm, ← integral_mul_const]
  simp [f, indicator]

private lemma centered (μ : Measure Plane) [IsProbabilityMeasure μ] (v : Plane)
    {m : ℕ} (hm : 1 ≤ m) (z : Plane) :
    moment μ v (fun r => r * ChiSq.density m r) z - m * moment μ v (ChiSq.density m) z =
    moment μ v (fun r => (r - m) * ChiSq.density m r) z := by
  unfold moment
  rw [← integral_const_mul, ← integral_sub
    (lift_weight (μ := μ) (ChiSq.integrable_weighted m)).integrableOn
    ((lift_weight (μ := μ) (ChiSq.integrable_density hm)).const_mul (m:ℝ)).integrableOn]
  simp only [sub_mul]

theorem weak_ibp (μ : Measure Plane) [IsProbabilityMeasure μ] (v : Plane)
    {m : ℕ} (hm : 1 ≤ m) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ z, (moment μ v (fun r => r * ChiSq.density m r) z -
      m * moment μ v (ChiSq.density m) z) * φ z) =
    2 * ∫ z, moment μ v (fun r => r * ChiSq.density m r) z * D φ v z := by
  have hq : IntegrableOn (fun r => (r - m) * ChiSq.density m r) (Ioi 0) := by
    simpa only [sub_mul, Pi.sub_apply] using! (ChiSq.integrable_weighted m).sub
      ((ChiSq.integrable_density hm).const_mul (m:ℝ))
  obtain ⟨hd, hk⟩ := D_test hc hs v
  simp_rw [centered μ v hm]
  rw [pairing μ v hq (hc.continuous.integrable_of_hasCompactSupport hs),
    pairing μ v (ChiSq.integrable_weighted m) (hd.integrable_of_hasCompactSupport hk),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => line_ibp hm hc hs a v)

variable {k : ℕ}

/-- Independent-coordinate representation. For each i, μ is the law of the
residual sums (Σ j≠i Rⱼ, Σ j≠i λⱼ Rⱼ). Only the two indicated marginals are needed. -/
def Factorized (s : Spectrum k) (u : Moments k) : Prop :=
  ∀ i, ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧
    (∀ z : Plane, u.F z.1 z.2 = moment μ (1, s.lam i) (ChiSq.density (s.mult i)) z) ∧
    (∀ z : Plane, u.G i z.1 z.2 =
      moment μ (1, s.lam i) (fun r => r * ChiSq.density (s.mult i) r) z)

theorem weak_moments {s : Spectrum k} {u : Moments k} (h : Factorized s u)
    (i : Fin k) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ z : Plane, (u.G i z.1 z.2 - s.mult i * u.F z.1 z.2) * φ z) =
      2 * ∫ z : Plane, u.G i z.1 z.2 * (D φ (1,0) z + s.lam i * D φ (0,1) z) := by
  obtain ⟨μ, hμ, hF, hG⟩ := h i
  have hd (z : Plane) : D φ (1, s.lam i) z = D φ (1,0) z + s.lam i * D φ (0,1) z := by
    unfold D
    rw [show ((1, s.lam i) : Plane) = (1,0) + s.lam i • ((0,1) : Plane) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
  simp_rw [hF, hG, ← hd]
  exact weak_ibp μ _ (s.mult_pos i) hc hs

open ProbabilityTheory

private lemma gamma_positive (m : ℕ) :
    gammaMeasure (m/2) (1/2) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (gammaPDF (m/2) (1/2)) := by
  rw [restrict_Ioi_eq_restrict_Ici, ← withDensity_indicator measurableSet_Ici, gammaMeasure]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · exact (indicator_of_mem hx _).symm
  · simp [indicator, gammaPDF, gammaPDFReal, hx]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Convert an expectation under independent variables to the product integral.
Take b = 1 for F and b = id for G. -/
theorem moment_of_indep {A : Ω → Plane} {R : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hA : Measurable A) (hR : Measurable R) (hind : IndepFun A R P)
    (hlaw : P.map R = gammaMeasure (m/2) (1/2)) (v z : Plane)
    {b : ℝ → ℝ} (hb : Measurable b) :
    (∫ ω in {ω | A ω + R ω • v ≤ z}, b (R ω) ∂P) =
      moment (P.map A) v (fun r => b r * ChiSq.density m r) z := by
  let S := {w : Plane × ℝ | total v w ≤ z}
  have hS : MeasurableSet S := (isClosed_le (total_cont v) continuous_const).measurableSet
  let g := S.indicator (fun w => b w.2)
  have hg : Measurable g := (hb.comp measurable_snd).indicator hS
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hm' : Measurable (gammaPDF (m/2) (1/2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hR.aemeasurable).mp hind
  have hw := hA.prodMk hR
  have he : MeasurableSet {ω | A ω + R ω • v ≤ z} := hS.preimage hw
  rw [← integral_indicator he]
  change (∫ ω, g (A ω, R ω) ∂P) = _
  rw [← integral_map hw.aemeasurable hg.aestronglyMeasurable, hmap, hlaw,
    gamma_positive, prod_withDensity_right hm',
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun w : Plane × ℝ => gammaPDF (m/2) (1/2) w.2) from hm'.comp measurable_snd)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), moment, ← integral_indicator (show MeasurableSet {w | total v w ≤ z} from hS)]
  apply integral_congr_ae
  filter_upwards with w
  have hn := gammaPDFReal_nonneg (show 0 < (m:ℝ)/2 by positivity)
    (show (0:ℝ) < 1/2 by norm_num) w.2
  simp only [one_div] at hn
  simp [g, S, indicator, gammaPDF, ChiSq.density, ENNReal.toReal_ofReal hn, smul_eq_mul, mul_comm]

theorem Factorized.of_indep {s : Spectrum k} {u : Moments k}
    (A : Fin k → Ω → Plane) (R : Fin k → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hR : ∀ i, Measurable (R i))
    (hind : ∀ i, IndepFun (A i) (R i) P)
    (hlaw : ∀ i, P.map (R i) = gammaMeasure (s.mult i / 2) (1/2))
    (hF : ∀ i (z : Plane), u.F z.1 z.2 =
      ∫ _ in {ω | A i ω + R i ω • ((1, s.lam i) : Plane) ≤ z}, (1:ℝ) ∂P)
    (hG : ∀ i (z : Plane), u.G i z.1 z.2 =
      ∫ ω in {ω | A i ω + R i ω • ((1, s.lam i) : Plane) ≤ z}, R i ω ∂P) :
    Factorized s u := by
  intro i
  refine ⟨P.map (A i), (Measure.isProbabilityMeasure_map_iff (hA i).aemeasurable).mpr inferInstance, ?_, ?_⟩
  · intro z
    rw [hF i z]
    simpa only [one_mul] using moment_of_indep (s.mult_pos i) (hA i) (hR i)
      (hind i) (hlaw i) (1, s.lam i) z (measurable_const (a := (1:ℝ)))
  · intro z
    rw [hG i z]
    exact moment_of_indep (s.mult_pos i) (hA i) (hR i) (hind i) (hlaw i) _ _ measurable_id

end HGM.Weak
