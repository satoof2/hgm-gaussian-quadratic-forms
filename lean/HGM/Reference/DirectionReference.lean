module
public import HGM.Fourier.InitialState
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real HGM.Normal HGM.Normal.Direction Filter Topology
namespace HGM.Reference.DirectionReference
variable {k : ℕ} (S : Spectrum k) (e : OrthonormalBasis (Index S) ℝ (Space S))

def D (s : ℝ) := ((dirichlet (shape S)).map (Z S)).real (Iic s)
/-- The benchmark calls this variable W. Normal.W stores the proportions. -/
def U (s : ℝ) (v : Space S) := X S e v / 2 * (Z S (W S e v) - s)
def law (s : ℝ) := (standard (Index S)).map (U S e s)

theorem measurableU (s : ℝ) : Measurable (U S e s) :=
  ((measurable_X S e).div_const _).mul
    (((measurable_Z S).comp (measurable_W S e)).sub_const _)

theorem sign (s : ℝ) : D S s = (law S e s).real (Iic 0) := by
  rw [D, law, ← W_law S e, Measure.map_map (measurable_Z S) (measurable_W S e),
    measureReal_def, measureReal_def, Measure.map_apply (measurableU S e s) measurableSet_Iic,
    Measure.map_apply ((measurable_Z S).comp (measurable_W S e)) measurableSet_Iic]
  congr 1
  apply measure_congr
  filter_upwards [X_pos S e] with v hv
  simp [U]
  constructor
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
  · exact fun h => le_of_not_gt fun h1 => (mul_pos (half_pos hv) (sub_pos.mpr h1)).not_ge h

def P (r : ℝ) := (chi S.n).real (Iic r)
def weight (y t : ℝ) := q S (y/t) / t

theorem P_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (P S) (ChiSq.density S.n r) r := by
  have hi : IntervalIntegrable (ChiSq.density S.n) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact (ChiSq.integrable_density (n_pos S)).mono_set Ioc_subset_Ioi_self
  have hc : ContinuousAt (ChiSq.density S.n) r := by
    apply ((q_cont S hr).div continuousAt_id hr.ne').congr
    filter_upwards [lt_mem_nhds hr] with t ht
    exact mul_div_cancel_left₀ _ ht.ne'
  refine (intervalIntegral.integral_hasDerivAt_right hi
    (stronglyMeasurable_gammaPDFReal _ _).stronglyMeasurableAtFilter hc).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  simpa [P, radial, intervalIntegral.integral_of_le ht.le] using
    radial_density S (fun _ => 1) t

theorem weight_eq {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    let a := (S.n:ℝ)/2
    weight S y t = (y/(2*t))^a * exp (-(y/(2*t))) / (t * Gamma a) := by
  intro a
  have h : 0 < y/t := by positivity
  rw [weight, q, ChiSq.density, gammaPDFReal, ite_eq_left h.le, rpow_sub_one h.ne',
    show y/(2*t) = (1/2)*(y/t) by ring, mul_rpow (by norm_num) h.le]
  unfold a
  field_simp


theorem decreasing {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun v => P S (y/v)) (-weight S y t) t := by
  convert (P_deriv S (div_pos hy ht)).comp t
    ((hasDerivAt_const t y).div (hasDerivAt_id' t) ht.ne') using 1
  · rfl
  unfold weight q
  ring


theorem weight_cont {y : ℝ} (hy : 0 < y) :
    ContinuousOn (weight S y) (Ioi 0) := by
  intro t ht
  exact ((q_cont S (div_pos hy ht)).comp (x := t) (f := fun v => y/v)
    (continuousAt_const.div continuousAt_id (ne_of_gt ht))).div continuousAt_id
      (ne_of_gt ht) |>.continuousWithinAt

/-- Integrate by parts against a single direction atom before averaging. -/
theorem parts {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : y/x ≤ hi S)
    {v : ℝ} (hv : v ∈ band S) :
    P S (min x (y/v)) = P S (y/hi S) +
      ∫ t in Ioc (y/x) (hi S), (Iic t).indicator (fun _ => weight S y t) v := by
  let a := max (y/x) v
  have ha : a ≤ hi S := max_le hz hv.2
  have hp : 0 < a := lt_of_lt_of_le (div_pos hy hx) (le_max_left _ _)
  have he : min x (y/v) = y/a := by
    have hvp := lt_of_lt_of_le (lo_pos S) hv.1
    rcases le_total (y/x) v with h|h
    · rw [min_eq_right ((div_le_iff₀ hvp).mpr (by rw [mul_comm]; exact (div_le_iff₀ hx).mp h)),
        show a = v from max_eq_right h]
    · rw [min_eq_left ((le_div_iff₀ hvp).mpr (by rw [mul_comm]; exact (le_div_iff₀ hx).mp h)),
        show a = y/x from max_eq_left h]
      field_simp
  have hi' : IntervalIntegrable (weight S y) volume a (hi S) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ha]
      exact (weight_cont S hy).mono (fun _ h => hp.trans_le h.1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => P S (y/t)) (f' := fun t => -weight S y t)
    (fun t ht => decreasing S hy (hp.trans_le ((uIcc_of_le ha ▸ ht : t ∈ Icc a (hi S)).1))) hi'.neg
  rw [intervalIntegral.integral_of_le ha, integral_neg] at h
  have he' : (fun t => (Iic t).indicator (fun _ => weight S y t) v) =
      (Ici v).indicator (weight S y) := by ext; simp [indicator]
  rw [he,he',integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rw [setIntegral_congr_set (show Ici v ∩ Ioc (y/x) (hi S) =ᵐ[volume] Ioc a (hi S) from by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ v by simp [ae_iff]] with t ht
    simp [a,max_lt_iff]; grind)]
  linarith


theorem cdf_formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : y/x ≤ hi S) :
    F S e x y = P S (y/hi S) +
      ∫ t in Ioc (y/x) (hi S), D S t * weight S y t := by
  let := dirichlet_prob _ (shape_pos S)
  let := chi_prob (n_pos S)
  let μ := dirichlet (shape S)
  let ν := volume.restrict (Ioc (y/x) (hi S))
  let f := fun p t => (Iic t).indicator (fun _ => weight S y t) (Z S p)
  have hi' : Integrable (weight S y) ν :=
    ((weight_cont S hy).mono (t := Icc (y/x) (hi S))
      (fun _ ht => (div_pos hy hx).trans_le ht.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    exact (hi'.comp_snd μ).indicator
      (measurableSet_le ((measurable_Z S).comp measurable_fst) measurable_snd)
  have hp : Measurable (P S) := by
    rw [show P S = radial S (fun _ => 1) by ext; simp [P,radial]]
    exact (radial_cont S (integrable_const (1:ℝ))).measurable
  rw [F_integral]
  refine (total_pairing S (f := fun t => P S (min x (y/t))) (by fun_prop)).trans ?_
  calc
    _ = ∫ p, (P S (y/hi S) + ∫ t, f p t ∂ν) ∂μ :=
      integral_congr_ae ((Z_mem S).mono fun _ h => parts S hx hy hz h)
    _ = _ := by
      have hh : Integrable (fun p => ∫ t, f p t ∂ν) μ := hf.integral_prod_left
      rw [integral_add (integrable_const (P S (y/hi S))) hh, integral_const,
        probReal_univ,one_smul, integral_integral_swap hf]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      change (∫ p, ((Z S) ⁻¹' Iic t).indicator (fun _ => weight S y t) p ∂μ) = _
      rw [integral_indicator (measurable_Z S measurableSet_Iic), setIntegral_const,smul_eq_mul,
        D,measureReal_def,measureReal_def,Measure.map_apply (measurable_Z S) measurableSet_Iic]

open HGM.Fourier
theorem gamma_sum (s : ℝ) : ∀ᵐ v ∂standard (Index S),
    U S e s v = ∑ j, (S.lam j - s) * V S e j v := by
  filter_upwards [X_pos S e] with v hv
  rw [U, Z_W]
  have he : X S e v / 2 * (Y S e v / X S e v - s) =
      (Y S e v - s * X S e v)/2 := by field_simp
  rw [he,Y,X,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by unfold V; ring)

open Complex in
theorem transform_eq (s t : ℝ) :
    transform (law S e s) t = ∏ j, Fourier.b t (S.lam j-s) ^ (-(shape S j:ℂ)) := by
  let f := fun v : Fin k → ℝ => ∏ j, Fourier.kernel t (S.lam j-s) (v j)
  have hm : Measurable f := by unfold f Fourier.kernel; fun_prop
  rw [transform, law, integral_map (measurableU S e s).aemeasurable (by fun_prop)]
  calc
    _ = ∫ v, f v ∂(standard (Index S)).map (fun x i => V S e i x) := by
      rw [integral_map (measurable_pi_iff.mpr (measurable_V S e)).aemeasurable
        hm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [gamma_sum S e s] with v hv
      rw [hv]
      simp [f, Fourier.kernel, ← Complex.exp_sum, Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [V_joint]
      let : ∀ j, IsProbabilityMeasure (gammaMeasure (shape S j) 1) :=
        fun j => isProbabilityMeasure_gammaMeasure (shape_pos S j) one_pos
      exact (integral_fintype_prod_eq_prod (μ := fun j => gammaMeasure (shape S j) 1)
        (fun j => Fourier.kernel t (S.lam j-s))).trans
          (Finset.prod_congr rfl (fun j _ => gamma_transform _ _ (shape_pos S j)))


open Complex in
theorem freq_int {s : ℝ} (hs : ∀ j, s ≠ S.lam j) (ha : 1 < (S.n:ℝ)/2) :
    Integrable (transform (law S e s)) := by
  let c := ∏ j, |S.lam j-s| ^ (-shape S j)
  have hA : (∑ j, shape S j) = (S.n:ℝ)/2 := by
    simp [shape,Spectrum.n,Finset.sum_div]
  have decay (t : ℝ) (ht : t ≠ 0) :
      ‖transform (law S e s) t‖ ≤ c * |t| ^ (-((S.n:ℝ)/2)) := by
    rw [transform_eq]
    simp only [norm_prod,← ofReal_neg,norm_cpow_real]
    calc
      _ ≤ ∏ j, |t * (S.lam j-s)| ^ (-shape S j) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        intro j _
        exact Real.rpow_le_rpow_of_nonpos
          (abs_pos.mpr (mul_ne_zero ht (sub_ne_zero.mpr (hs j).symm)))
          ((le_max_right _ _).trans (b_lower _ _)) (neg_nonpos.mpr (shape_pos S j).le)
      _ = _ := by
        simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Finset.prod_mul_distrib,
          ← Real.rpow_sum_of_pos (abs_pos.mpr ht),Finset.sum_neg_distrib,hA,c]
        ring
  have hc : Continuous (transform (law S e s)) := by
    rw [show transform (law S e s) = _ from funext (transform_eq S e s)]
    apply continuous_finsetProd
    intro j _
    exact (show Continuous (fun t => Fourier.b t (S.lam j-s)) by unfold Fourier.b; fun_prop).cpow
      continuous_const (fun t => mem_slitPlane_iff.mpr (.inl (by simp)))
  have h := (integrableOn_Ioi_rpow_of_lt (by linarith : -((S.n:ℝ)/2) < -1) zero_lt_one).const_mul c
  have right : IntegrableOn (transform (law S e s)) (Ioi 1) := by
    apply Integrable.mono' h hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    simpa [abs_of_pos hp] using decay t hp.ne'
  have left : IntegrableOn (transform (law S e s)) (Iio (-1)) := by
    have hi := ((integrable_indicator_iff measurableSet_Ioi).mpr h).comp_neg
    apply Integrable.mono' hi.integrableOn hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t (ht : t < -1)
    have hn : t < 0 := by linarith
    have hy : -t ∈ Ioi (1:ℝ) := by rw [mem_Ioi]; linarith
    simpa [Function.comp_def, indicator_of_mem hy, abs_of_neg hn] using decay t hn.ne
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 by
    ext x; simp]
  exact integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨left,hc.integrableOn_Icc⟩,right⟩


/-- Absorb the inverse radial factor by lowering the Gamma shape. -/
theorem gamma_shift {a : ℝ} (ha : 1 < a) (f : ℝ → ℝ) :
    (a-1) * (∫ r, f r ∂gammaMeasure a (1/2)) =
      ∫ r, (r/2) * f r ∂gammaMeasure (a-1) (1/2) := by
  have hp : 0 < a-1 := by linarith
  have he (b : ℝ) (hb : 0 < b) (g : ℝ → ℝ) :
      (∫ r, g r ∂gammaMeasure b (1/2)) = ∫ r, gammaPDFReal b (1/2) r * g r := by
    rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (gammaPDF b (1/2)) from (measurable_gammaPDFReal _ _).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg hb (by norm_num : (0:ℝ)<1/2) _),smul_eq_mul]
  rw [he _ (by linarith),he _ hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ r : ℝ, r ≠ 0 by simp [ae_iff]] with r hr
  rcases lt_or_gt_of_ne hr with h|h
  · simp [gammaPDFReal,not_le.mpr h]
  · have hg : Gamma a = (a-1)*Gamma (a-1) := by simpa using Gamma_add_one hp.ne'
    simp only [gammaPDFReal, ite_eq_left h.le, hg,
      rpow_sub_one (by norm_num : (1:ℝ)/2 ≠ 0), rpow_sub_one h.ne']
    field_simp

theorem slice_mass (a b : ℝ) :
    (∫ _ in Z S ⁻¹' Icc a b, (1:ℝ) ∂dirichlet (shape S)) =
      ∑ i, ∫ v in Icc a b, g S i v := by
  let := dirichlet_prob _ (shape_pos S)
  have hi (i : Fin k) : Integrable (fun p => p i) (dirichlet (shape S)) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
    filter_upwards [dirichlet_simplex S] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (hp.1 i), ← hp.2]
    exact Finset.single_le_sum (fun j _ => (hp.1 j).le) (Finset.mem_univ i)
  simp_rw [g_density S _ measurableSet_Icc]
  rw [← integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  exact integral_congr_ae ((ae_restrict_of_ae (dirichlet_simplex S)).mono fun _ h => h.2.symm)

theorem radial_pos : ∀ᵐ r ∂chi S.n, 0 < r := by
  let b := EuclideanSpace.basisFun (Index S) ℝ
  rw [← X_law S b, ae_map_iff (measurable_X S b).aemeasurable measurableSet_Ioi]
  exact X_pos S b

theorem interval (s a b : ℝ) :
    (law S e s).real (Icc a b) =
      ∫ r, ∑ i, ∫ v in Icc (s+a/(r/2)) (s+b/(r/2)), g S i v ∂volume ∂chi S.n := by
  let := chi_prob (n_pos S)
  let := dirichlet_prob _ (shape_pos S)
  let E := {p : ℝ × (Fin k → ℝ) | (p.1/2)*(Z S p.2-s) ∈ Icc a b}
  have he : MeasurableSet E := ((measurable_fst.div_const (2:ℝ)).mul
    (((measurable_Z S).comp measurable_snd).sub_const s)) measurableSet_Icc
  have h := integral_prod (E.indicator (fun _ => (1:ℝ)))
    ((integrable_const _ (μ := (chi S.n).prod (dirichlet (shape S)))).indicator he)
  rw [← X_W_law S e, integral_map ((measurable_X S e).prodMk (measurable_W S e)).aemeasurable
    (measurable_const.indicator he).aestronglyMeasurable] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [law, measureReal_def, Measure.map_apply (measurableU S e s) measurableSet_Icc]
    change _ = ∫ x, (U S e s ⁻¹' Icc a b).indicator (fun _ => (1:ℝ)) x ∂standard (Index S)
    rw [integral_indicator (measurableU S e s measurableSet_Icc), setIntegral_const,
      smul_eq_mul,mul_one,measureReal_def]
  · apply integral_congr_ae
    filter_upwards [radial_pos S] with r hr
    rw [← slice_mass, ← integral_indicator (measurable_Z S measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with w
    have hp := half_pos hr
    simp only [indicator, E,mem_ofPred_eq,mem_preimage,mem_Icc]
    congr 1
    apply propext
    rw [mul_comm (r/2), ← div_le_iff₀ hp, ← le_div_iff₀ hp]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith


instance law_finite (s : ℝ) : IsFiniteMeasure (law S e s) := by
  unfold law
  infer_instance

instance noAtoms (s : ℝ) : NullSingletonClass (law S e s) := by
  constructor
  intro a
  have h := interval S e s a a
  simp [measureReal_def] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

def reduced := gammaMeasure ((S.n:ℝ)/2-1) (1/2)

theorem reduced_pos : ∀ᵐ r ∂reduced S, 0 < r := by
  rw [ae_iff]
  simp only [not_lt]
  change reduced S (Iic 0) = 0
  rw [reduced,gammaMeasure,withDensity_apply _ measurableSet_Iic,← restrict_Iio_eq_restrict_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem scaled {s ε : ℝ} (ha : 1 < (S.n:ℝ)/2) (hε : 0 < ε) :
    ((S.n:ℝ)/2-1) * ((law S e s).real (Icc (-ε) ε)/(2*ε)) =
      ∫ r, ∑ i, dirAverage S s i (ε/(r/2)) ∂reduced S := by
  rw [interval, ← integral_div, chi, gamma_shift ha]
  apply integral_congr_ae
  filter_upwards [reduced_pos S] with r hr
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp : 0 < ε/(r/2) := by positivity
  rw [dirAverage, cumulative, cumulative, intervalIntegral.integral_Iic_sub_Iic
    (integrable_g S i).integrableOn (integrable_g S i).integrableOn,
    intervalIntegral.integral_of_le (by linarith), neg_div, ← sub_eq_add_neg,
    integral_Icc_eq_integral_Ioc]
  field_simp

def fS (s : ℝ) := ∑ i, deriv (cumulative S i) s
def fW (s : ℝ) := inverseDensity (law S e s)

/-- Match symmetric interval averages with the continuous Fourier representative. -/
theorem zero_density {s : ℝ} (hs : ∀ j, s ≠ S.lam j) (ha : 1 < (S.n:ℝ)/2) :
    fS S s = ((S.n:ℝ)/2-1) * fW S e s 0 := by
  let : IsProbabilityMeasure (reduced S) :=
    isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)
  choose C hC using fun i => dirAverage_bound S e s i hs
  have h : Tendsto (fun ε : ℝ => ∫ r, ∑ i, dirAverage S s i (ε/(r/2)) ∂reduced S)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, fS S s ∂reduced S)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∑ i, C i) ?_ ?_
      (integrable_const _) ?_
    · refine .of_forall fun ε => Measurable.aestronglyMeasurable ?_
      apply Finset.measurable_sum
      intro i _
      have hm := (cumulative_cont S i).measurable
      unfold dirAverage
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [reduced_pos S] with r hr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i _ (by positivity))
    · filter_upwards [reduced_pos S] with r hr
      apply tendsto_finsetSum
      intro i _
      apply (dirAverage_limit S e s i hs).comp
        (show Tendsto (fun ε : ℝ => ε/(r/2)) (𝓝[>] 0) (𝓝[>] 0) from ?_)
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using! (tendsto_id.mono_left
          (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)).div_const (r/2)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact show 0 < ε/(r/2) by positivity
  rw [integral_const,probReal_univ,one_smul] at h
  refine tendsto_nhds_unique h ?_
  apply ((inverse_limit _ (freq_int S e hs ha)).const_mul ((S.n:ℝ)/2-1)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε using scaled S e ha hε


theorem normalized (r : ℝ) :
    P S r = (gammaMeasure ((S.n:ℝ)/2) 1).real (Iic (r/2)) := by
  rw [P,chi,← (gamma_unit_rate ((S.n:ℝ)/2) (by norm_num : (0:ℝ)<1/2)).map_eq,
    measureReal_def,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext t
  simp only [mem_preimage,mem_Iic]
  constructor <;> intro <;> linarith

theorem fS_ae : fS S =ᵐ[volume] total S := by
  refine EventuallyEq.trans ?_ (sum_density_ae S)
  filter_upwards [ae_all_iff.mpr (cumulative_ae S)] with t ht
  exact Finset.sum_congr rfl fun i _ => ht i

include e in
theorem fS_cont {s : ℝ} (hs : ∀ j, s ≠ S.lam j) : ContinuousAt (fS S) s := by
  unfold fS
  apply tendsto_finsetSum
  exact fun i _ =>
    (cumulative_twice S e (fun j => sub_ne_zero.mpr (hs j).symm) i).continuousAt

theorem fW_density {s : ℝ} (hs : ∀ j, s ≠ S.lam j) (ha : 1 < (S.n:ℝ)/2) :
    Continuous (fW S e s) ∧ ∀ a b : ℝ, (law S e s).real (Icc a b) =
      ∫ t in Icc a b, fW S e s t :=
  ⟨inverse_continuous _ (freq_int S e hs ha),inverse_interval _ (freq_int S e hs ha)⟩

theorem density_formula (ha : 1 < (S.n:ℝ)/2) (x y : ℝ) :
    F S e x y = ∫ t in band S, (((S.n:ℝ)/2-1) * fW S e t 0) * P S (min x (y/t)) := by
  rw [F_integral]
  apply integral_congr_ae
  have h : ∀ᵐ t : ℝ, ∀ j, t ≠ S.lam j := ae_all_iff.mpr fun j => by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae (fS_ae S)] with t ht he
  rw [← he, zero_density S e ht ha]
  rfl
end HGM.Reference.DirectionReference
