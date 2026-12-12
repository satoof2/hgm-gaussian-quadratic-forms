module

public import HGM.Regularity
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace HGM.Normal.Direction
variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))

def lo := s.lam ⟨0, by have := s.two_le; omega⟩
def hi := s.lam ⟨k-1, by have := s.two_le; omega⟩
def band := Icc (lo s) (hi s)
theorem lo_pos : 0 < lo s := s.pos _
theorem Z_mem : ∀ᵐ w ∂dirichlet (shape s), Z s w ∈ band s := by
  filter_upwards [dirichlet_simplex s] with w hw
  constructor
  · calc
      lo s = ∑ i, lo s * w i := by rw [← Finset.mul_sum, hw.2, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (s.ordered.monotone (Fin.le_def.mpr (Nat.zero_le _))) (hw.1 i).le
  · calc
      _ ≤ ∑ i, hi s * w i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (s.ordered.monotone (Fin.le_def.mpr (by simp; omega))) (hw.1 i).le
      _ = hi s := by rw [← Finset.mul_sum, hw.2, mul_one]

def total (t : ℝ) := (((dirichlet (shape s)).map (Z s)).rnDeriv volume t).toReal

theorem total_pairing {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t in band s, total s t * f t) = ∫ w, f (Z s w) ∂dirichlet (shape s) := by
  let := dirichlet_prob _ (shape_pos s)
  unfold band
  rw [← integral_indicator measurableSet_Icc]
  simp_rw [indicator_mul_right]
  unfold total
  change (∫ t, (((dirichlet (shape s)).map (Z s)).rnDeriv volume t).toReal • (Icc (lo s) (hi s)).indicator f t) = _
  rw [integral_rnDeriv_smul (Z_ac s), integral_map (measurable_Z s).aemeasurable
    (hf.indicator measurableSet_Icc).aestronglyMeasurable]
  exact integral_congr_ae ((Z_mem s).mono fun w hw => indicator_of_mem hw _)

theorem weighted_pairing (i : Fin k) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t in band s, g s i t * f t) = ∫ w, w i * f (Z s w) ∂dirichlet (shape s) := by
  unfold band
  rw [← integral_indicator measurableSet_Icc]
  simp_rw [indicator_mul_right]
  rw [g_pairing s i (hf.indicator measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [Z_mem s] with w hw using congrArg (w i * ·) (indicator_of_mem hw _)


private lemma chi_eval {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) :
    (∫ x, f x ∂chi m) = ∫ x in Ioi (0:ℝ), ChiSq.density m x * f x := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hn := gammaPDFReal_nonneg (show 0 < (m:ℝ)/2 by positivity) (show (0:ℝ) < 1/2 by norm_num)
  rw [chi, gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF (m/2) (1/2)) from (measurable_gammaPDFReal _ _).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [gammaPDF, gammaPDFReal, not_le.mpr h, indicator, not_lt.mpr h.le]
  · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
    simp only [gammaPDF, ChiSq.density, ENNReal.toReal_ofReal (hn _), smul_eq_mul]

private lemma chi_mean {m : ℕ} (hm : 0 < m) : (∫ x, x ∂chi m) = m := by
  let := chi_prob hm
  have h := ChiSq.ibp (u := fun _ => 1) (du := fun _ => 0) (C := 1) (D := 0)
    hm (fun x _ => hasDerivAt_const _ _) continuousOn_const (by simp) (by simp)
  have he := chi_eval hm (fun _ => 1)
  simp [Measure.real] at he
  simp only [mul_one, mul_zero, integral_zero, sub_mul] at h
  rw [integral_sub (ChiSq.integrable_weighted m)
    ((ChiSq.integrable_density hm).const_mul _), integral_const_mul, ← he, mul_one] at h
  rw [chi_eval hm]
  simpa only [mul_comm] using! sub_eq_zero.mp h

theorem mass (i : Fin k) : (∫ t, g s i t) = shape s i / ((s.n : ℝ)/2) := by
  let b := EuclideanSpace.basisFun (Index s) ℝ
  let := chi_prob (n_pos s)
  let := dirichlet_prob _ (shape_pos s)
  have h := integral_prod_mul (μ := chi s.n) (ν := dirichlet (shape s))
    (fun r => r) (fun w => w i)
  rw [← X_W_law s b, integral_map ((measurable_X s b).prodMk (measurable_W s b)).aemeasurable
    (show Measurable (fun z : ℝ × (Fin k → ℝ) => z.1 * z.2 i) by fun_prop).aestronglyMeasurable,
    chi_mean (n_pos s)] at h
  have hr := chi_mean (s.mult_pos i)
  rw [← R_law s b i, integral_map (measurable_R s b i).aemeasurable
    (show Measurable (fun t : ℝ => t) from measurable_id).aestronglyMeasurable] at hr
  dsimp only at h
  rw [integral_congr_ae ((recover_R s b).mono fun v hv => hv i), hr] at h
  have hg := g_density s i MeasurableSet.univ
  simp only [preimage_univ, setIntegral_univ] at hg
  have hn : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  rw [hg, shape, eq_div_iff (by positivity)]
  linarith


private theorem coord_int (i : Fin k) : Integrable (fun w => w i) (dirichlet (shape s)) := by
  let := dirichlet_prob _ (shape_pos s)
  refine (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
  filter_upwards [dirichlet_simplex s] with w hw
  rw [Real.norm_eq_abs, abs_of_pos (hw.1 i), ← hw.2]
  exact Finset.single_le_sum (fun j _ => (hw.1 j).le) (Finset.mem_univ i)

theorem weighted_sum :
    (fun t => ∑ i, s.lam i * g s i t) =ᵐ[volume] fun t => t * total s t := by
  let := dirichlet_prob _ (shape_pos s)
  have hw (i) := (coord_int s i).const_mul (s.lam i)
  have hg (i) := (integrable_g s i).const_mul (s.lam i)
  have hz : Integrable (Z s) (dirichlet (shape s)) := integrable_finsetSum _ fun i _ => hw i
  have ht : Integrable (fun t => total s t * t) := by
    exact (integrable_rnDeriv_smul_iff (f := fun t => t) (Z_ac s)).mpr
      ((integrable_map_measure (show Measurable (fun t : ℝ => t) from measurable_id).aestronglyMeasurable
        (measurable_Z s).aemeasurable).mpr hz)
  simp_rw [mul_comm _ (total s _)]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (integrable_finsetSum _ fun i _ => hg i).integrableOn)
    (fun _ _ _ => ht.integrableOn) ?_
  intro a ha _
  rw [integral_finsetSum _ (fun i _ => (hg i).integrableOn)]
  simp_rw [integral_const_mul, g_density s _ ha, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hw i).integrableOn),
    ← integral_indicator ha]
  -- Convert the restricted direction moment to a pushforward integral.
  have hh := integral_rnDeriv_smul (f := a.indicator (fun t => t)) (Z_ac s)
  rw [integral_map (measurable_Z s).aemeasurable
    ((show Measurable (fun t : ℝ => t) from measurable_id).indicator ha).aestronglyMeasurable] at hh
  rw [← integral_indicator (measurable_Z s ha)]
  simpa [indicator, mem_preimage, total, Z, mul_ite] using! hh.symm

def radial (u : ℝ → ℝ) (a : ℝ) := ∫ r in Iic a, u r ∂chi s.n
theorem radial_density (u : ℝ → ℝ) (a : ℝ) :
    radial s u a = ∫ r in Ioc 0 a, ChiSq.density s.n r * u r := by
  rw [radial, ← integral_indicator measurableSet_Iic, chi_eval (n_pos s)]
  simp_rw [← indicator_mul_right (Iic a) (ChiSq.density s.n) u]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]

theorem chi_int : Integrable (fun r => r) (chi s.n) := by
  by_contra h
  have hn : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  exact hn.ne ((integral_undef h).symm.trans (chi_mean (n_pos s)))

theorem radial_cont {u : ℝ → ℝ} (hu : Integrable u (chi s.n)) :
    Continuous (radial s u) := by
  let := chi_prob (n_pos s)
  have h : chi s.n ≪ volume := withDensity_absolutelyContinuous _ _
  rw [continuous_iff_continuousAt]
  intro a
  unfold radial
  simp_rw [← integral_indicator measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖u r‖)
    (.of_forall fun _ => hu.aestronglyMeasurable.indicator measurableSet_Iic)
    (.of_forall fun _ => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _) hu.norm ?_
  filter_upwards [h.ae_le (show ∀ᵐ r : ℝ, r ≠ a by simp [ae_iff])] with r hr
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hr with hr|hr
  · filter_upwards [lt_mem_nhds hr] with t ht
    simp [hr.le, ht.le]
  · filter_upwards [gt_mem_nhds hr] with t ht
    simp [indicator, not_le.mpr hr, not_le.mpr ht]


private theorem split_event {u : ℝ → ℝ} {v : (Fin k → ℝ) → ℝ}
    (mu : Measurable u) (mv : Measurable v)
    (hu : Integrable u (chi s.n)) (hv : Integrable v (dirichlet (shape s))) (x y : ℝ) :
    (∫ a in event s b x y, u (X s b a) * v (W s b a) ∂standard (Index s)) =
    ∫ w, v w * radial s u (min x (y / Z s w)) ∂dirichlet (shape s) := by
  let := chi_prob (n_pos s)
  let := dirichlet_prob _ (shape_pos s)
  let E := {p : ℝ × (Fin k → ℝ) | p.1 ≤ min x (y / Z s p.2)}
  have he : MeasurableSet E := measurableSet_le measurable_fst
    (measurable_const.min (measurable_const.div ((measurable_Z s).comp measurable_snd)))
  let f := fun p : ℝ × (Fin k → ℝ) => u p.1 * v p.2
  have hf : Measurable f := (mu.comp measurable_fst).mul (mv.comp measurable_snd)
  have h := integral_prod_symm (E.indicator f) ((hu.mul_prod hv).indicator he)
  rw [← X_W_law s b, integral_map ((measurable_X s b).prodMk (measurable_W s b)).aemeasurable
    (hf.indicator he).aestronglyMeasurable] at h
  rw [← integral_indicator (measurable_event s b x y)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    have hw := Z_mem s
    rw [← W_law s b] at hw
    filter_upwards [X_pos s b, ae_of_ae_map (measurable_W s b).aemeasurable hw] with a ha hz
    have hp := (lo_pos s).trans_le hz.1
    have eq : X s b a * Z s (W s b a) = Y s b a := by rw [Z_W, mul_div_cancel₀ _ ha.ne']
    simp [event, indicator, E, f, le_min_iff, le_div_iff₀ hp, eq]
    congr 1
  · apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    dsimp only
    rw [radial, ← integral_indicator measurableSet_Iic, ← integral_const_mul]
    simp [indicator, E, f, mul_ite, mul_comm]

theorem F_integral (x y : ℝ) :
    F s b x y = ∫ t in band s, total s t * (chi s.n).real (Iic (min x (y/t))) := by
  let := chi_prob (n_pos s)
  let := dirichlet_prob _ (shape_pos s)
  have h := split_event s b (u := fun _ => 1) (v := fun _ => 1) measurable_const
    measurable_const (integrable_const _) (integrable_const _) x y
  have hm : Measurable (fun t : ℝ => radial s (fun _ => 1) (min x (y/t))) :=
    (radial_cont s (integrable_const _)).measurable.comp (by fun_prop)
  simp only [one_mul] at h
  have he := h.trans (total_pairing s hm).symm
  simpa [F, radial, setIntegral_const] using! he

def Q := radial s (fun r => r)
theorem Q_density (a : ℝ) : Q s a = ∫ r in Ioc 0 a, r * ChiSq.density s.n r := by
  rw [Q, radial_density]
  simp_rw [mul_comm]

theorem G_integral (i : Fin k) (x y : ℝ) :
    G s b i x y = ∫ t in band s, g s i t * Q s (min x (y/t)) := by
  have hm : Measurable (fun t : ℝ => Q s (min x (y/t))) :=
    (radial_cont s (chi_int s)).measurable.comp (by fun_prop)
  rw [weighted_pairing s i hm, Q, ← split_event s b (u := fun r => r)
    (v := fun w => w i) measurable_id (measurable_pi_apply i) (chi_int s) (coord_int s i)]
  exact integral_congr_ae ((ae_restrict_of_ae (recover_R s b)).mono fun v hv => (hv i).symm)

def q (r : ℝ) := r * ChiSq.density s.n r
theorem q_cont {a : ℝ} (ha : 0 < a) : ContinuousAt (q s) a := by
  have h := (ChiSq.hasDerivAt_twice_weighted (m := s.n) ha).continuousAt.div_const 2
  simpa only [q, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using! h

theorem Q_deriv {a : ℝ} (ha : 0 < a) : HasDerivAt (Q s) (q s a) a := by
  have hi : IntervalIntegrable (q s) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    exact (ChiSq.integrable_weighted s.n).mono_set Ioc_subset_Ioi_self
  have hm : Measurable (q s) := measurable_id.mul (measurable_gammaPDFReal _ _)
  refine (intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (q_cont s ha)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ha] with r hr
  rw [Q_density, intervalIntegral.integral_of_le hr.le]
  rfl


/-- The range of the moving endpoint stays in a compact positive interval.
The Lipschitz estimate includes increments crossing the switch. -/
private theorem under_integral (i : Fin k) {U V : ℝ → ℝ} {a : ℝ}
    (hu : LipschitzWith 1 U) (hv : LipschitzWith 1 V)
    (hx : 0 < U a) (hy : 0 < V a) {d : ℝ → ℝ} (hd : Measurable d)
    (diff : ∀ t ∈ band s, t ≠ V a / U a →
      HasDerivAt (fun r => g s i t * Q s (min (U r) (V r/t))) (d t) a) :
    HasDerivAt (fun r => G s b i (U r) (V r)) (∫ t in band s, d t) a := by
  have hl := lo_pos s
  have hh : 0 < hi s := s.pos _
  let L := min (U a / 2) (V a / 2 / hi s)
  let K := Icc L (U a + 1)
  have hp : 0 < L := lt_min (by positivity) (by positivity)
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := L) (b := U a + 1)).exists_bound_of_continuousOn
    (f := q s) (fun _ h => (q_cont s (hp.trans_le h.1)).continuousWithinAt)
  have near : ∀ᶠ r in 𝓝 a, U a / 2 < U r ∧ U r < U a + 1 ∧ V a / 2 < V r :=
    (hu.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hx))).and
      ((hu.continuous.continuousAt.eventually (gt_mem_nhds (by linarith : U a < U a + 1))).and
      (hv.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hy))))
  obtain ⟨ε, he, hn⟩ := Metric.eventually_nhds_iff.mp near
  let m := fun r t => min (U r) (V r / t)
  have mem {r t} (hr : r ∈ Metric.ball a ε) (ht : t ∈ band s) : m r t ∈ K := by
    obtain ⟨h₁,h₂,h₃⟩ := hn hr
    exact ⟨le_min ((min_le_left _ _).trans h₁.le)
      ((min_le_right _ _).trans (div_le_div₀ ((half_pos hy).trans h₃).le h₃.le (hl.trans_le ht.1) ht.2)),
      (min_le_left _ _).trans h₂.le⟩
  let B := max 1 (1 / lo s)
  have lip {r u t : ℝ} (ht : t ∈ band s) :
      ‖m r t - m u t‖ ≤ B * ‖r-u‖ := by
    have ht' := hl.trans_le ht.1
    have h₁ := hu.dist_le_mul r u
    have h₂ := hv.dist_le_mul r u
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h₁ h₂
    simp only [Real.norm_eq_abs, B]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact h₁.trans (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    rw [← sub_div, abs_div, abs_of_pos ht', one_div, inv_mul_eq_div]
    exact div_le_div₀ (abs_nonneg _) h₂ hl ht.1
  let f := fun r t => g s i t * Q s (m r t)
  have hm (r) : Measurable (f r) := (measurable_g s i).mul
    ((radial_cont s (chi_int s)).measurable.comp (show Measurable (m r) by unfold m; fun_prop))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := L) (b := U a + 1)).exists_bound_of_continuousOn
    (radial_cont s (chi_int s)).continuousOn
  have hi' : IntegrableOn (f a) (band s) := by
    refine ((integrable_g s i).norm.mul_const D).integrableOn.mono' (hm a).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (band s) from measurableSet_Icc)] with t ht
    simp only [f, norm_mul]
    exact mul_le_mul_of_nonneg_left (hD _ (mem (Metric.mem_ball_self he) ht)) (norm_nonneg _)
  simp_rw [G_integral s b]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := f) (F' := d)
    (bound := fun t => ‖g s i t‖ * (|C| * B)) (Metric.ball_mem_nhds a he) (.of_forall fun r => (hm r).aestronglyMeasurable)
    hi' hd.aestronglyMeasurable ?_ ((integrable_g s i).norm.mul_const _).integrableOn ?_).2
  · filter_upwards [ae_restrict_mem (show MeasurableSet (band s) from measurableSet_Icc)] with t ht
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro r hr u hru
    have hq := (convex_Icc L (U a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (h : x ∈ Icc L (U a + 1)) => (Q_deriv s (hp.trans_le h.1)).hasDerivWithinAt)
      (fun x h => (hc x h).trans (le_abs_self C)) (mem hru ht) (mem hr ht)
    simp only [f, ← mul_sub, norm_mul, Real.coe_nnabs]
    refine le_trans (mul_le_mul_of_nonneg_left (hq.trans
      (mul_le_mul_of_nonneg_left (lip ht) (abs_nonneg _))) (norm_nonneg _)) ?_
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (show MeasurableSet (band s) from measurableSet_Icc),
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ V a / U a by simp [ae_iff])] with t ht hne
    exact diff t ht hne


theorem extend_integral (i : Fin k) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t in band s, g s i t * f t) = ∫ t, g s i t * f t :=
  (weighted_pairing s i hf).trans (g_pairing s i hf).symm

variable {x y : ℝ}

theorem T_deriv (i : Fin k) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun r => G s b i r y)
      (x * ChiSq.density s.n x * ∫ t in Iio (y/x), g s i t) x := by
  let f := (Iio (y/x)).indicator (fun _ => q s x)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iio
  have eq : x * ChiSq.density s.n x * (∫ t in Iio (y/x), g s i t) =
      ∫ t in band s, g s i t * f t := by
    rw [extend_integral s i hf, ← integral_indicator measurableSet_Iio, ← integral_const_mul]
    simp [f, q, indicator, mul_ite, mul_comm]
  rw [eq]
  refine under_integral s b i (U := fun r => r) (V := fun _ => y) LipschitzWith.id
    ((LipschitzWith.const y).weaken (zero_le)) hx hy ((measurable_g s i).mul hf) ?_
  intro t ht hne
  have hp := (lo_pos s).trans_le ht.1
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : x < y/t := (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hx).mp h)
    rw [show f t = q s x from indicator_of_mem (show t ∈ Iio (y/x) from h) _]
    refine ((Q_deriv s hx).const_mul (g s i t)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hh] with r hr
    rw [min_eq_left hr.le]
  · have hh : y/t < x := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hx).mp h)
    rw [show f t = 0 from indicator_of_notMem (show t ∉ Iio (y/x) from not_lt.mpr h.le) _, mul_zero]
    refine (hasDerivAt_const x (g s i t * Q s (y/t))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hh] with r hr
    rw [min_eq_right hr.le]

theorem S_deriv (i : Fin k) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (G s b i x)
      (∫ t in Ioi (y/x), y / t^2 * ChiSq.density s.n (y/t) * g s i t) y := by
  let f := (Ioi (y/x)).indicator (fun t => y / t^2 * ChiSq.density s.n (y/t))
  have hf : Measurable f := (Measurable.mul (by fun_prop)
    ((measurable_gammaPDFReal _ _).comp (measurable_const.div measurable_id))).indicator measurableSet_Ioi
  have eq : (∫ t in Ioi (y/x), y / t^2 * ChiSq.density s.n (y/t) * g s i t) =
      ∫ t in band s, g s i t * f t := by
    rw [extend_integral s i hf, ← integral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_ite, mul_comm]
  rw [eq]
  refine under_integral s b i (U := fun _ => x) (V := fun r => r)
    ((LipschitzWith.const x).weaken (zero_le)) LipschitzWith.id hx hy
    ((measurable_g s i).mul hf) ?_
  intro t ht hne
  have hp := (lo_pos s).trans_le ht.1
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : x*t < y := by rw [mul_comm]; exact (lt_div_iff₀ hx).mp h
    rw [show f t = 0 from indicator_of_notMem (show t ∉ Ioi (y/x) from not_lt.mpr h.le) _, mul_zero]
    refine (hasDerivAt_const y (g s i t * Q s x)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hh] with r hr
    rw [min_eq_left ((lt_div_iff₀ hp).mpr hr).le]
  · have hh : y < x*t := by rw [mul_comm]; exact (div_lt_iff₀ hx).mp h
    have he : f t = q s (y/t) * (1/t) := by
      unfold f
      rw [indicator_of_mem (show t ∈ Ioi (y/x) from h), q]
      simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
      ring
    rw [he]
    refine (((Q_deriv s (div_pos hy hp)).comp y ((hasDerivAt_id' y).div_const t)).const_mul
      (g s i t)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hh] with r hr
    rw [min_eq_right ((div_lt_iff₀ hp).mpr hr).le]
    rfl

theorem T_integral (i : Fin k) (hx : 0 < x) (hy : 0 < y) :
    (moments s b).T i x y = x * ChiSq.density s.n x * ∫ t in Iio (y/x), g s i t :=
  (T_deriv s b i hx hy).deriv

theorem S_integral (i : Fin k) (hx : 0 < x) (hy : 0 < y) :
    (moments s b).S i x y = ∫ t in Ioi (y/x), y / t^2 * ChiSq.density s.n (y/t) * g s i t :=
  (S_deriv s b i hx hy).deriv

private theorem sum_rays :
    ∀ᵐ p : Weak.Plane, (∑ i, s.lam i * g s i (p.2/p.1)) =
      p.2/p.1 * total s (p.2/p.1) := by
  have hm : Measurable (fun t => ∑ i, s.lam i * g s i t) :=
    Finset.measurable_sum _ fun i _ => (measurable_g s i).const_mul _
  have hn : Measurable (fun t => t * total s t) :=
    measurable_id.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hd : Measurable (fun p : Weak.Plane => p.2/p.1) := measurable_snd.div measurable_fst
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp hd) (hn.comp hd))).mpr
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  have he : ∀ᵐ t ∂Measure.map (· * x⁻¹) volume, (∑ i, s.lam i * g s i t) = t * total s t := by
    rw [Real.map_volume_mul_right (inv_ne_zero hx)]
    exact Measure.ae_smul_measure (weighted_sum s) _
  simpa only [Function.comp_apply, div_eq_mul_inv] using
    (ae_map_iff (measurable_id'.mul_const x⁻¹).aemeasurable (measurableSet_eq_fun hm hn)).mp he

/-- The RN representative is identified with the continuous mixed derivative
only almost everywhere on each open spectral region. -/
theorem f_classical_ae (gap : Gap k) :
    (fun p : Weak.Plane => (moments s b).f p.1 p.2) =ᵐ[volume.restrict (region s gap)]
    fun p => ChiSq.density s.n p.1 * total s (p.2 / p.1) / p.1 := by
  filter_upwards [ae_restrict_mem (region_open s gap).measurableSet,
    ae_restrict_of_ae (sum_rays s), ae_all_iff.mpr (fun i => M_classical_ae b i gap)]
    with p hp hs hm
  apply mul_left_cancel₀ (y_ne_zero hp)
  rw [← sum_lam_M hp (partials_on b gap)]
  calc
    _ = ChiSq.density s.n p.1 * ∑ i, s.lam i * g s i (p.2/p.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hm i, M]
      ring
    _ = _ := by rw [hs]; ring

end HGM.Normal.Direction
