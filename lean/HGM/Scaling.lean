module
public import Mathlib.Analysis.Calculus.Deriv.Prod

public import HGM.Dirichlet
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
set_option maxHeartbeats 1000000


/-! Weighted direction densities and weak scaling for the normal model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace HGM.Normal

variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))

def Z (w : Fin k → ℝ) := ∑ i, s.lam i * w i

theorem measurable_Z : Measurable (Z s) := by unfold Z; fun_prop

theorem Z_W (x : Space s) : Z s (W s b x) = Y s b x / X s b x := by
  simp only [Z, W, Y, Finset.sum_div, mul_div_assoc]

private def slope (l : ℝ) (q : Weak.Plane × ℝ) :=
  (q.1.2 + q.2 * l) / (q.1.1 + q.2)

/-- Invert the slope off the chosen eigenvalue. No density for the residual
pair is required, even when only one block remains. -/
private lemma slice_null {t : Set ℝ} (ht : volume t = 0) (a : Weak.Plane) (l : ℝ) :
    volume {r : ℝ | a.1 + r ≠ 0 ∧ slope l (a,r) ∈ t ∧ slope l (a,r) ≠ l} = 0 := by
  let f := fun z : ℝ => (a.2 - z * a.1) / (z - l)
  have hd : DifferentiableOn ℝ f (t \ {l}) := by
    intro z hz
    exact ((differentiableAt_const _).sub
      (differentiableAt_id.mul_const a.1) |>.div
      (differentiableAt_id.sub_const l) (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd (measure_mono_null sdiff_subset ht))
  rintro r ⟨hr, ht', hl⟩
  refine ⟨slope l (a,r), ⟨ht', hl⟩, (div_eq_iff (sub_ne_zero.mpr hl)).mpr ?_⟩
  have h : slope l (a,r) * (a.1 + r) = a.2 + r * l := div_mul_cancel₀ _ hr
  linarith

private lemma avoid_null {t : Set ℝ} (ht : MeasurableSet t) (hn : volume t = 0) (i : Fin k) :
    ∀ᵐ x ∂standard (Index s), Z s (W s b x) ∈ t → Z s (W s b x) = s.lam i := by
  let A := residual s b i
  let P := standard (Index s)
  let bad := {q : Weak.Plane × ℝ | q.1.1 + q.2 ≠ 0 ∧
    slope (s.lam i) q ∈ t ∧ slope (s.lam i) q ≠ s.lam i}
  have hm : Measurable (slope (s.lam i)) := by unfold slope; fun_prop
  have hb : MeasurableSet bad := (measurableSet_eq_fun
    (measurable_fst.fst.add measurable_snd) measurable_const).compl.inter
    ((hm ht).inter (measurableSet_eq_fun hm measurable_const).compl)
  have ha : Measurable A := Finset.measurable_sum _ fun j _ =>
    (measurable_R s b j).smul measurable_const
  have hr := measurable_R s b i
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hr.aemeasurable).mp
    (residual_indep s b i)
  have hnull : P.map (fun x => (A x, R s b i x)) bad = 0 := by
    rw [hmap, R_law]
    let := chi_prob (s.mult_pos i)
    rw [Measure.prod_apply hb]
    refine (lintegral_congr (g := fun _ => 0) (fun a => ?_)).trans lintegral_zero
    exact withDensity_absolutelyContinuous _ _ (slice_null hn a (s.lam i))
  rw [Measure.map_apply (ha.prodMk hr) hb] at hnull
  have hgood : ∀ᵐ x ∂P, (A x, R s b i x) ∉ bad := by
    rw [ae_iff]; simpa only [not_not] using! hnull
  filter_upwards [hgood, X_pos s b] with x hx hpos
  have h1 : (A x).1 + R s b i x = X s b x := by
    simpa [A] using congrArg Prod.fst (residual_add s b i x)
  have h2 : (A x).2 + R s b i x * s.lam i = Y s b x :=
    congrArg Prod.snd (residual_add s b i x)
  rw [Z_W]
  intro hz
  apply Classical.byContradiction
  intro hne
  apply hx
  simp only [bad, mem_ofPred_eq, slope, h1, h2]
  exact ⟨hpos.ne', hz, hne⟩

theorem Z_ac : (dirichlet (shape s)).map (Z s) ≪ volume := by
  let b := EuclideanSpace.basisFun (Index s) ℝ
  refine Measure.AbsolutelyContinuous.mk fun t ht hn => ?_
  rw [← W_law s b, Measure.map_map (measurable_Z s) (measurable_W s b),
    Measure.map_apply ((measurable_Z s).comp (measurable_W s b)) ht]
  let i : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) s.two_le⟩
  let j : Fin k := ⟨1, s.two_le⟩
  have hij : s.lam i < s.lam j := s.ordered (show i < j from Nat.zero_lt_one)
  suffices h : ∀ᵐ x ∂standard (Index s), Z s (W s b x) ∉ t by
    simpa only [not_not, Function.comp_apply, preimage] using ae_iff.mp h
  filter_upwards [avoid_null s b ht hn i, avoid_null s b ht hn j] with x hi hj
  exact fun h => hij.ne ((hi h).symm.trans (hj h))

def weightedDir (i : Fin k) :=
  ((dirichlet (shape s)).withDensity (fun w => ENNReal.ofReal (w i))).map (Z s)

theorem weightedDir_ac (i : Fin k) : weightedDir s i ≪ volume :=
  ((withDensity_absolutelyContinuous _ _).map (measurable_Z s)).trans (Z_ac s)

private theorem coord_bound (i : Fin k) :
    ∀ᵐ w ∂dirichlet (shape s), 0 < w i ∧ w i ≤ 1 := by
  filter_upwards [dirichlet_simplex s] with w hw
  refine ⟨hw.1 i, ?_⟩
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => (hw.1 j).le) (Finset.mem_univ i)

instance weightedDir_finite (i : Fin k) : IsFiniteMeasure (weightedDir s i) := by
  let := dirichlet_prob _ (shape_pos s)
  have h : IsFiniteMeasure ((dirichlet (shape s)).withDensity (fun w => ENNReal.ofReal (w i))) := by
    apply isFiniteMeasure_withDensity
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
    filter_upwards [coord_bound s i] with w hw
    exact ENNReal.ofReal_le_one.mpr hw.2
  unfold weightedDir
  infer_instance

/-- A measurable representative of the weighted directional density. -/
def g (i : Fin k) (t : ℝ) := ((weightedDir s i).rnDeriv volume t).toReal

theorem measurable_g (i : Fin k) : Measurable (g s i) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem integrable_g (i : Fin k) : Integrable (g s i) := by
  rw [← integrableOn_univ]
  exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)

theorem g_pairing (i : Fin k) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, g s i t * f t) = ∫ w, w i * f (Z s w) ∂dirichlet (shape s) := by
  change (∫ t, ((weightedDir s i).rnDeriv volume t).toReal • f t) = _
  rw [integral_rnDeriv_smul (weightedDir_ac s i), weightedDir,
    integral_map (measurable_Z s).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_pi_apply i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [coord_bound s i] with w hw
  rw [ENNReal.toReal_ofReal hw.1.le, smul_eq_mul]

theorem g_density (i : Fin k) {t : Set ℝ} (ht : MeasurableSet t) :
    (∫ z in t, g s i z) = ∫ w in Z s ⁻¹' t, w i ∂dirichlet (shape s) := by
  rw [← integral_indicator ht, ← integral_indicator (measurable_Z s ht)]
  simpa [indicator, mem_preimage] using!
    g_pairing s i ((measurable_const (a := (1:ℝ))).indicator ht)

theorem g_expectation (i : Fin k) {t : Set ℝ} (ht : MeasurableSet t) :
    (∫ z in t, g s i z) =
      ∫ v in {v | Z s (W s b v) ∈ t}, W s b v i ∂standard (Index s) := by
  rw [g_density s i ht, ← W_law s b]
  exact setIntegral_map (measurable_Z s ht) (measurable_pi_apply i).aestronglyMeasurable
    (measurable_W s b).aemeasurable

/-- A density representing the mixed derivative, before passage to classical
derivatives of the CDF. -/
def M (i : Fin k) (p : Weak.Plane) :=
  ChiSq.density s.n p.1 * g s i (p.2 / p.1)

theorem M_nonneg (i : Fin k) (p : Weak.Plane) : 0 ≤ M s i p := by
  have hp : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  exact mul_nonneg (gammaPDFReal_nonneg (show 0 < (s.n:ℝ)/2 by positivity)
    (show (0:ℝ) < 1/2 by norm_num) _) ENNReal.toReal_nonneg

theorem measurable_M (i : Fin k) : Measurable (M s i) :=
  ((measurable_gammaPDFReal _ _).comp measurable_fst).mul
    ((measurable_g s i).comp (measurable_snd.div measurable_fst))

private lemma xp_zero (n : ℕ) {x : ℝ} (hx : ¬0 < x) : x * ChiSq.density n x = 0 := by
  rcases (not_lt.mp hx).eq_or_lt with h|h
  · rw [h, zero_mul]
  · simp [ChiSq.density, gammaPDFReal, not_le.mpr h]

private lemma xp_int (n : ℕ) : Integrable (fun x => x * ChiSq.density n x) := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp (ChiSq.integrable_weighted n)
  exact fun x hx => by_contradiction fun h => hx (xp_zero n h)

theorem integrable_M (i : Fin k) : Integrable (M s i) := by
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff (measurable_M s i).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    exact ((integrable_g s i).comp_div hx).const_mul (ChiSq.density s.n x)
  · have h := (xp_int s.n).norm.mul_const (∫ t, ‖g s i t‖)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [M, norm_mul, Real.norm_eq_abs, integral_const_mul]
    rw [Measure.integral_comp_div (fun t => |g s i t|), smul_eq_mul]
    ring

private lemma bounded_mul {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f u : α → ℝ} {C : ℝ} (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ C) : Integrable (fun x => f x * u x) μ := by
  simpa only [mul_comm (u _)] using hf.bdd_mul hu.aestronglyMeasurable (ae_of_all _ hb)

variable {φ : Weak.Plane → ℝ} {C : ℝ}

/-- The Jacobian x of y = xz cancels the denominator in Wᵢ. -/
theorem M_rays (i : Fin k) (hm : Measurable φ) (hb : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p, M s i p * φ p) =
      ∫ x in Ioi (0:ℝ), x * ChiSq.density s.n x * ∫ t, g s i t * φ (x,x*t) := by
  have hi := bounded_mul (integrable_M s i) hm hb
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [xp_zero _ hx, zero_mul])]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [M, ChiSq.density, gammaPDFReal, not_le.mpr h]
  · have he (y : ℝ) : M s i (x,y) * φ (x,y) =
        ChiSq.density s.n x * (g s i (y/x) * φ (x,x*(y/x))) := by
      rw [mul_div_cancel₀ _ hx, M, mul_assoc]
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_div (fun t => g s i t * φ (x,x*t)),
      abs_of_pos h, smul_eq_mul]
    ring

private lemma chi_int : Integrable (fun x : ℝ => x) (chi s.n) := by
  have hm : Measurable (gammaPDF (s.n/2) (1/2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [chi, gammaMeasure, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  have hn := gammaPDFReal_nonneg (show 0 < (s.n:ℝ)/2 by positivity) (show (0:ℝ) < 1/2 by norm_num)
  simpa only [gammaPDF, ENNReal.toReal_ofReal (hn _), smul_eq_mul, ChiSq.density,
    mul_comm] using xp_int s.n

private lemma chi_integral (f : ℝ → ℝ) :
    (∫ x, x * f x ∂chi s.n) = ∫ x in Ioi (0:ℝ), x * ChiSq.density s.n x * f x := by
  have hm : Measurable (gammaPDF (s.n/2) (1/2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [chi, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [xp_zero _ hx, zero_mul])]
  have hp : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  have hn := gammaPDFReal_nonneg (show 0 < (s.n:ℝ)/2 by positivity) (show (0:ℝ) < 1/2 by norm_num)
  simp only [gammaPDF, ENNReal.toReal_ofReal (hn _), smul_eq_mul, ChiSq.density, mul_assoc,
    mul_left_comm]

theorem M_pairing (i : Fin k) (hm : Measurable φ) (hb : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p, M s i p * φ p) =
      ∫ v, R s b i v * φ (X s b v, Y s b v) ∂standard (Index s) := by
  let := dirichlet_prob _ (shape_pos s)
  let := chi_prob (n_pos s)
  let f := fun q : ℝ × (Fin k → ℝ) => φ (q.1, q.1 * Z s q.2)
  have hf : Measurable f := hm.comp (measurable_fst.prodMk
    (measurable_fst.mul ((measurable_Z s).comp measurable_snd)))
  let u := fun q : ℝ × (Fin k → ℝ) => q.1 * q.2 i * f q
  have hu : Measurable u := by unfold u; fun_prop
  have hw : Integrable (fun w => w i) (dirichlet (shape s)) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
    filter_upwards [coord_bound s i] with w h
    simpa [Real.norm_eq_abs, abs_of_pos h.1] using h.2
  have hi : Integrable u ((chi s.n).prod (dirichlet (shape s))) :=
    bounded_mul ((chi_int s).mul_prod hw) hf (fun _ => hb _)
  calc
    _ = ∫ q, u q ∂(chi s.n).prod (dirichlet (shape s)) := by
      rw [M_rays s i hm hb, integral_prod _ hi]
      simp only [u, f, mul_assoc, integral_const_mul]
      rw [chi_integral]
      apply integral_congr_ae
      filter_upwards with x
      rw [g_pairing s i (show Measurable (fun t => φ (x,x*t)) by fun_prop)]
      simp only [mul_assoc]
    _ = _ := by
      rw [← X_W_law s b, integral_map ((measurable_X s b).prodMk
        (measurable_W s b)).aemeasurable hu.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [recover_R s b, X_pos s b] with v hv hp
      simp only [u, f, hv, Z_W, mul_div_cancel₀ _ hp.ne']

theorem G_cdf (i : Fin k) (p : Weak.Plane) :
    G s b i p.1 p.2 = ∫ q in Iic p, M s i q := by
  have h := M_pairing s b i ((measurable_const (a := (1:ℝ))).indicator
    (measurableSet_Iic (a := p))) (C := 1) (by intro q; by_cases hq : q ≤ p <;> simp [indicator, hq])
  rw [G, ← integral_indicator (measurable_event s b _ _), ← integral_indicator measurableSet_Iic]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with v
    by_cases hv : (X s b v, Y s b v) ≤ p
    · rw [indicator_of_mem (show v ∈ event s b p.1 p.2 from hv), indicator_of_mem
        (show (X s b v, Y s b v) ∈ Iic p from hv), mul_one]
    · rw [indicator_of_notMem (show v ∉ event s b p.1 p.2 from hv), indicator_of_notMem
        (show (X s b v, Y s b v) ∉ Iic p from hv), mul_zero]
  · simp [indicator]

/-- Pair a CDF with a test function by integrating the test over upper quadrants. -/
theorem G_pairing (i : Fin k) (hi : Integrable φ) :
    (∫ p : Weak.Plane, G s b i p.1 p.2 * φ p) = ∫ q, M s i q * Weak.H φ q := by
  let f := fun (q p : Weak.Plane) => if q ≤ p then M s i q * φ p else 0
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hs : MeasurableSet {z : Weak.Plane × Weak.Plane | z.1 ≤ z.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    convert ((integrable_M s i).mul_prod hi).indicator hs using 1
    funext z
    simp [indicator, f, Function.uncurry]
  have hinner (q : Weak.Plane) : (∫ p, f q p) = M s i q * Weak.H φ q := by
    rw [Weak.H, ← integral_indicator measurableSet_Ici, ← integral_const_mul]
    simp [f, indicator]
  simp_rw [← hinner]
  rw [integral_integral_swap hf]
  apply integral_congr_ae
  filter_upwards with p
  rw [G_cdf s b i p, ← integral_indicator measurableSet_Iic, ← integral_mul_const]
  simp [f, indicator]

open Weak (Plane D H)

def mixedTest (φ : Plane → ℝ) := D (D φ (1,0)) (0,1)

private lemma test_dx (hc : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (D φ (1,0)) :=
  (hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma mixed_int (hc : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    Integrable (mixedTest φ) := by
  have h := Weak.D_test (test_dx hc) (Weak.D_test (hc.of_le (by norm_num)) hs (1,0)).2 (0,1)
  exact h.1.integrable_of_hasCompactSupport h.2

private lemma vertical (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (x y : ℝ) :
    (∫ t in Ici y, D φ (0,1) (x,t)) = -φ (x,y) := by
  have hk : HasCompactSupport (fun t => φ (x,t)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hs.image continuous_snd) ?_
    exact fun t ht => ⟨(x,t), subset_tsupport φ ht, rfl⟩
  have hd (t : ℝ) : deriv (fun u => φ (x,u)) t = D φ (0,1) (x,t) :=
    ((hc.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))).deriv
  rw [← restrict_Ioi_eq_restrict_Ici]
  simp_rw [← hd]
  exact hk.integral_Ioi_deriv_eq (hc.comp (contDiff_const.prodMk contDiff_id)) y

theorem H_mixed (hc : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (p : Plane) :
    H (mixedTest φ) p = φ p := by
  have h1 : ContDiff ℝ 1 φ := hc.of_le (by norm_num)
  have hk : HasCompactSupport (fun t => φ (t,p.2)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hs.image continuous_fst) ?_
    exact fun t ht => ⟨(t,p.2), subset_tsupport φ ht, rfl⟩
  have hd (t : ℝ) : deriv (fun u => φ (u,p.2)) t = D φ (1,0) (t,p.2) :=
    ((h1.differentiable (by norm_num) (t,p.2)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t p.2))).deriv
  rw [H, show Ici p = Ici p.1 ×ˢ Ici p.2 from rfl, Measure.volume_eq_prod,
    setIntegral_prod _ (mixed_int hc hs).integrableOn]
  unfold mixedTest
  simp_rw [vertical (test_dx hc) (Weak.D_test h1 hs (1,0)).2, ← hd]
  rw [integral_neg, ← restrict_Ioi_eq_restrict_Ici,
    hk.integral_Ioi_deriv_eq (show ContDiff ℝ 1 (fun u => φ (u,p.2)) from
      h1.comp (contDiff_id.prodMk contDiff_const)), neg_neg]

/-- Distributional mixed derivative on the full threshold plane. -/
theorem weak_mixed (i : Fin k) (hc : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    (∫ p : Plane, G s b i p.1 p.2 * mixedTest φ p) = ∫ p, M s i p * φ p := by
  rw [G_pairing s b i (mixed_int hc hs)]
  simp_rw [H_mixed hc hs]

/-- For fixed slope the angular factor needs no regularity. -/
theorem ray_deriv (i : Fin k) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => M s i (r,r*t)) ((s.h x - 1/2) * M s i (x,x*t)) x := by
  have h := (ChiSq.hasDerivAt_twice_weighted (m := s.n) hx).div
    ((hasDerivAt_id' x).const_mul 2) (by positivity)
  have hp : HasDerivAt (ChiSq.density s.n) ((s.h x - 1/2) * ChiSq.density s.n x) x := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (show ChiSq.density s.n =ᶠ[nhds x] (fun r => 2 * (r * ChiSq.density s.n r) / (2*r)) from
        (lt_mem_nhds hx).mono fun r hr => by dsimp only; rw [← mul_assoc, mul_div_cancel_left₀ _ (by positivity)])
    convert h using 1
    unfold Spectrum.h
    field_simp
    ring
  rw [M, mul_div_cancel_left₀ _ hx.ne', ← mul_assoc]
  refine (hp.mul_const (g s i t)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with r hr
  rw [M, mul_div_cancel_left₀ _ (ne_of_gt hr)]

private def du (φ : Plane → ℝ) (p : Plane) := φ p + D φ p p

private lemma du_test (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Continuous (du φ) ∧ HasCompactSupport (du φ) := by
  refine ⟨hc.continuous.add ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_id), hs.mono' ?_⟩
  intro p hp
  by_contra hn
  have hz : fderiv ℝ φ p = 0 := not_ne_iff.mp (fun h => hn (support_fderiv_subset ℝ h))
  exact hp (by simp [du, D, hz, image_eq_zero_of_notMem_tsupport hn])

private def scaleTest (φ : Plane → ℝ) (p : Plane) :=
  (p.1 - s.n) * φ p - 2 * du φ p

private lemma scale_test (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Continuous (scaleTest s φ) ∧ HasCompactSupport (scaleTest s φ) := by
  have hd := (du_test hc hs).1
  refine ⟨((continuous_fst.sub continuous_const).mul hc.continuous).sub
    (continuous_const.mul hd), hs.mono' ?_⟩
  intro p hp
  by_contra hn
  have hz : fderiv ℝ φ p = 0 := not_ne_iff.mp (fun h => hn (support_fderiv_subset ℝ h))
  exact hp (by simp [scaleTest, du, D, hz, image_eq_zero_of_notMem_tsupport hn])

private lemma scale_line (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (t : ℝ) :
    (∫ x in Ioi (0:ℝ), x * ChiSq.density s.n x * scaleTest s φ (x,x*t)) = 0 := by
  let u := fun x : ℝ => x * φ (x,x*t)
  let v := fun x : ℝ => du φ (x,x*t)
  have hd (x : ℝ) : HasDerivAt u (v x) x := by
    have h := (hc.differentiable (by norm_num) (x,x*t)).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id' x) ((hasDerivAt_id' x).mul_const t))
    have he : ((x,x*t) : Plane) = x • ((1,t) : Plane) := by ext <;> simp
    have hD : D φ (x,x*t) (x,x*t) = x * D φ (1,t) (x,x*t) := by
      unfold D
      exact (congrArg (fderiv ℝ φ (x,x*t)) he).trans (map_smul _ _ _)
    unfold D at hD
    simpa only [u, v, du, D, hD, one_mul, Function.comp_def] using! (hasDerivAt_id' x).mul h
  obtain ⟨hdc, hdk⟩ := du_test hc hs
  obtain ⟨B, hB⟩ := hdk.exists_bound_of_continuous hdc
  obtain ⟨A, hA⟩ := (hs.mul_left (f := Prod.fst)).exists_bound_of_continuous
    (continuous_fst.mul hc.continuous)
  have hv : Continuous v := hdc.comp (continuous_id'.prodMk (continuous_id'.mul continuous_const))
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have bu : ∀ x > 0, ‖u x‖ ≤ A := fun x _ => hA (x,x*t)
  have bv : ∀ x > 0, ‖v x‖ ≤ B := fun x _ => hB (x,x*t)
  have hi := ChiSq.ibp (n_pos s) (fun x _ => hd x) hv.continuousOn bu bv
  obtain ⟨h₀, h₁⟩ := ChiSq.integrable_test (n_pos s) hu.continuousOn bu
  have h₂ := (ChiSq.integrable_test (n_pos s) hv.continuousOn bv).2
  have h₃ : IntegrableOn (fun x => (x - s.n) * ChiSq.density s.n x * u x) (Ioi 0) := by
    simpa only [Pi.sub_apply, sub_mul, mul_assoc] using! h₁.sub (h₀.const_mul (s.n:ℝ))
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub h₃ (h₂.const_mul 2)] at hi
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards with x
  simp only [scaleTest, u, v]
  ring

/-- Adjoint form of 2x Mₓ + 2y Mᵧ = (n-2-x)M. The divergence of (2x,2y)
is 4, giving the shift by 2 in the test-function identity. -/
theorem weak_scaling (i : Fin k) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ p : Plane, M s i p * ((p.1 - s.n - 2) * φ p -
      2 * (p.1 * D φ (1,0) p + p.2 * D φ (0,1) p))) = 0 := by
  have he (p : Plane) : (p.1 - s.n - 2) * φ p -
      2 * (p.1 * D φ (1,0) p + p.2 * D φ (0,1) p) = scaleTest s φ p := by
    have hd : D φ p p = p.1 * D φ (1,0) p + p.2 * D φ (0,1) p := by
      have hp : p = p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane) := by ext <;> simp
      unfold D
      exact (congrArg (fderiv ℝ φ p) hp).trans (by rw [map_add, map_smul, map_smul]; rfl)
    rw [scaleTest, du, hd]
    ring
  obtain ⟨hd,hk⟩ := scale_test s hc hs
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hd
  let f := fun (x t : ℝ) => x * ChiSq.density s.n x * g s i t * scaleTest s φ (x,x*t)
  have hf : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    exact bounded_mul ((ChiSq.integrable_weighted s.n).integrable.mul_prod (integrable_g s i))
      (show Measurable (fun p : Plane => scaleTest s φ (p.1,p.1*p.2)) by fun_prop)
      (fun p => hB (p.1,p.1*p.2))
  simp_rw [he]
  rw [M_rays s i hd.measurable hB]
  refine Eq.trans ?_ ((integral_integral_swap hf).trans ?_)
  · simp only [f, mul_assoc, integral_const_mul]
  · have hz (t : ℝ) : (∫ x in Ioi (0:ℝ), f x t) = 0 := by
      have h := congrArg (fun a : ℝ => g s i t * a) (scale_line s hc hs t)

      rw [mul_zero, ← integral_const_mul] at h
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards with x
      unfold f
      ring
    simp_rw [hz, integral_zero]

end HGM.Normal
