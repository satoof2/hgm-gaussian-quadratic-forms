module
public import HGM.Examples.EqualDensity
public import HGM.AngularEquation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology HGM.EqualDensity HGM.Normal
namespace HGM.CentralLog

def integr (δ t : ℝ) := (√(1+t^2)*√(t^2+δ))⁻¹

/-- Inverse substitution for t = cot θ. -/
theorem cot_sub {δ : ℝ} (h : 0 < δ) :
    K (1-δ) = ∫ t in Ioi 0, integr δ t := by
  let f := fun t => π/2 - arctan t
  have hi : f '' Ioi 0 = Ioo 0 (π/2) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨sub_pos.mpr (arctan_lt_pi_div_two t),
        sub_lt_self _ (arctan_pos.mpr ht)⟩
    · intro hy
      obtain ⟨t, ht⟩ := (show π/2-y ∈ range arctan by
        rw [range_arctan]; constructor <;> linarith [hy.1,hy.2,pi_pos])
      exact ⟨t, arctan_pos.mp (by linarith [hy.2]), by unfold f; linarith⟩
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (-(1+t^2)⁻¹) (Ioi 0) t :=
    by simpa only [one_div] using ((hasDerivAt_arctan t).const_sub (π/2)).hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn f (Ioi 0) := by
    intro a _ b _ hab
    exact arctan_injective (by unfold f at hab; linarith)
  rw [K, ← hi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [kernel, f,integr]
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), sin_pi_div_two_sub, cos_arctan,
    div_pow, sq_sqrt (by positivity), show 1-(1-δ)*(1^2/(1+t^2)) = (t^2+δ)/(1+t^2) by
      field_simp; ring, sqrt_div (by positivity)]
  field_simp
  nlinarith [sq_sqrt (show 0 ≤ 1+t^2 by positivity)]

def base (δ t : ℝ) := (√(t^2+δ))⁻¹

theorem primitive {δ : ℝ} (h : 0 < δ) :
    (∫ t in Ioc 0 1, base δ t) = log (1+√(1+δ)) - log δ / 2 := by
  let F := fun t : ℝ => log (t + √(t^2+δ))
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt F (base δ t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hp := ht.1
    have a : HasDerivAt (fun x : ℝ => x^2+δ) (2*t) t := by
      simpa [Pi.pow_def] using ((hasDerivAt_id' t).pow 2).add_const δ
    convert ((hasDerivAt_id' t).add (a.sqrt (by positivity))).log (by dsimp; positivity) using 1
    dsimp [base]
    field_simp
    ring
  have hc : Continuous (base δ) := by
    unfold base
    exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [F,log_sqrt h.le]

theorem bounds {δ : ℝ} (h : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    integr δ t ≤ base δ t ∧ base δ t ≤ integr δ t + 1 := by
  have ha : 1 ≤ √(1+t^2) := by
    nlinarith [sq_sqrt (show 0 ≤ 1+t^2 by positivity), sqrt_nonneg (1+t^2)]
  have hb : t ≤ √(t^2+δ) := by
    nlinarith [sq_sqrt (show 0 ≤ t^2+δ by positivity), sqrt_nonneg (t^2+δ)]
  have hc : √(1+t^2) ≤ 1+t := by
    nlinarith [sq_sqrt (show 0 ≤ 1+t^2 by positivity)]
  unfold integr base
  constructor
  · rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) ha)
  · field_simp
    nlinarith [le_mul_of_one_le_left (sqrt_nonneg (t^2+δ)) ha]

theorem K_bound {δ : ℝ} (h : 0 < δ) (h1 : δ ≤ 1) :
    |K (1-δ) + log δ / 2| ≤ 3 := by
  have hc : Continuous (integr δ) := by
    unfold integr
    exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  have hb : Continuous (base δ) := by
    unfold base
    exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  have hj : IntegrableOn (integr δ) (Ioc 0 1) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk : IntegrableOn (base δ) (Ioc 0 1) := hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn (t) : 0 ≤ integr δ t := by unfold integr; positivity
  have H (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : integr δ t ≤ t ^ (-2:ℝ) := by
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [rpow_neg ht0.le, rpow_two, integr, ← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    conv_lhs => rw [sq]
    apply mul_le_mul _ _ ht0.le (sqrt_nonneg _)
    · nlinarith [sq_sqrt (show 0 ≤ 1+t^2 by positivity), sqrt_nonneg (1+t^2)]
    · nlinarith [sq_sqrt (show 0 ≤ t^2+δ by positivity), sqrt_nonneg (t^2+δ)]
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one
  have hu : IntegrableOn (integr δ) (Ioi 1) := by
    refine Integrable.mono' hi hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn t)] using H t ht
  have ht := setIntegral_mono_on hu hi measurableSet_Ioi H
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at ht
  norm_num at ht
  have hz := integral_nonneg (μ := volume.restrict (Ioi (1:ℝ))) (f := integr δ) hn
  have a := setIntegral_mono_on hj hk measurableSet_Ioc (fun _ ht => (bounds h ht.1.le).1)
  have hi1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have b := setIntegral_mono_on hk (hj.add hi1) measurableSet_Ioc (fun _ ht => (bounds h ht.1.le).2)
  simp only [Pi.add_apply] at b
  rw [integral_add hj hi1, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul] at b
  norm_num at b
  rw [primitive h] at a b
  have hl := log_nonneg (show 1 ≤ 1+√(1+δ) by linarith [sqrt_nonneg (1+δ)])
  have hh := log_le_sub_one_of_pos (show 0 < 1+√(1+δ) by positivity)
  have hs : √(1+δ) ≤ 2 := by nlinarith [sq_sqrt (show 0 ≤ 1+δ by positivity)]
  rw [cot_sub h, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hj hu, abs_le]
  constructor <;> linarith

theorem formula_bound {s : ℝ} (h : 0 < s) (h1 : s < 1) :
    |formula s + log s / (2*π)| ≤ 5 / π := by
  let d := 2/(1+s)
  have hd : 1 ≤ d := (le_div_iff₀ (by positivity : 0 < 1+s)).mpr (by linarith)
  have hd2 : d ≤ 2 := (div_le_iff₀ (by positivity : 0 < 1+s)).mpr (by linarith)
  have hp : 0 < d := by linarith
  have hb := K_bound (mul_pos h hp) (by unfold d; field_simp; linarith)
  rw [log_mul h.ne' hp.ne', abs_le] at hb
  have hl := log_nonneg hd
  have hh := log_le_sub_one_of_pos hp
  have ht : -1 ≤ s * log s := by
    have hw := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv] at hw
    nlinarith [mul_inv_cancel₀ h.ne',mul_le_mul_of_nonneg_left hw h.le]
  have ha : 1 ≤ √(1+s) := by nlinarith [sq_sqrt (show 0 ≤ 1+s by positivity), sqrt_nonneg (1+s)]
  have hc : √(1+s) ≤ 1+s := by nlinarith [sq_sqrt (show 0 ≤ 1+s by positivity)]
  have hn := log_nonpos h.le h1.le
  have hu := mul_le_mul_of_nonpos_right hc hn
  have hv := mul_le_mul_of_nonpos_right ha hn
  rw [formula, show (1-s)/(1+s) = 1-s*d by unfold d; field_simp; ring, abs_le]
  constructor <;> field_simp <;> linarith

open Asymptotics
theorem remainder :
    (fun u => EqualDensity.g u + log |u| / (2*π)) =O[𝓝[≠] 0] (fun _ => (1:ℝ)) := by
  refine IsBigO.of_bound (5/π) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) one_pos)] with u hu hb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
  rw [EqualDensity.g, ite_eq_left hb, norm_one, mul_one, Real.norm_eq_abs]
  exact formula_bound (abs_pos.mpr hu) hb

theorem log_ratio :
    Tendsto (fun u => EqualDensity.g u / log |u|) (𝓝[≠] 0) (𝓝 (-1/(2*π))) := by
  have hn : Tendsto (Norm.norm ∘ log) (𝓝[≠] 0) atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsNE_zero)
    exact Eventually.of_forall fun x => neg_le_abs _
  have h := (remainder.trans_isLittleO (isLittleO_const_left.mpr (Or.inr hn))).tendsto_div_nhds_zero
  rw [neg_div, ← zero_sub (1/(2*π))]
  apply (h.sub_const (1/(2*π))).congr'
  filter_upwards [tendsto_log_nhdsNE_zero.eventually (eventually_lt_atBot 0)] with u hu
  simp only [log_abs]
  rw [add_div, div_right_comm (log u), div_self hu.ne]
  ring

theorem divergence : Tendsto EqualDensity.g (𝓝[≠] 0) atTop := by
  have ht := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsNE_zero).atTop_mul_const
    (by positivity : (0:ℝ) < (2*π)⁻¹)

  apply tendsto_atTop.2
  intro r
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) one_pos), ht.eventually (eventually_ge_atTop (r+5/π))] with u hu hb hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
  have hh := (abs_le.mp (formula_bound (abs_pos.mpr hu) hb)).1
  rw [log_abs] at hh
  simp only [Function.comp_apply, ← div_eq_mul_inv, neg_div] at hr
  rw [EqualDensity.g, ite_eq_left hb]
  linarith

/-- Compare increments using the monotonicity of F ± f on one gap. -/
private theorem control {S : Set ℝ} (hs : Convex ℝ S) {f F df dF : ℝ → ℝ}
    (hf : ∀ t ∈ S, HasDerivAt f (df t) t) (hF : ∀ t ∈ S, HasDerivAt F (dF t) t)
    (hb : ∀ t ∈ S, |df t| ≤ dF t) {a b : ℝ} (ha : a ∈ S) (hb' : b ∈ S) (hab : a ≤ b) :
    |f b - f a| ≤ F b - F a := by
  have plus (x) (hx : x ∈ S) := (hF x hx).add (hf x hx)
  have minus (x) (hx : x ∈ S) := (hF x hx).sub (hf x hx)
  have m : MonotoneOn (F + f) S := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => dF t + df t) hs
      (fun t ht => (plus t ht).continuousAt.continuousWithinAt)
      (fun t ht => (plus t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    linarith [(abs_le.mp (hb t (interior_subset ht))).1]
  have n : MonotoneOn (F - f) S := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => dF t - df t) hs
      (fun t ht => (minus t ht).continuousAt.continuousWithinAt)
      (fun t ht => (minus t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    linarith [(abs_le.mp (hb t (interior_subset ht))).2]
  have h1 := m ha hb' hab
  have h2 := n ha hb' hab
  simp only [Pi.add_apply,Pi.sub_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private theorem side_limit {S : Set ℝ} (hs : Convex ℝ S) {f F df dF : ℝ → ℝ}
    (hf : ∀ t ∈ S, HasDerivAt f (df t) t) (hF : ∀ t ∈ S, HasDerivAt F (dF t) t)
    (hb : ∀ t ∈ S, |df t| ≤ dF t) (hc : Continuous F)
    {L : Filter ℝ} [L.NeBot] (hl : L ≤ 𝓝 2) (hm : S ∈ L) :
    ∃ v, Tendsto f L (𝓝 v) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε he => ?_⟩
  have h := ((hc.tendsto 2).mono_left hl).eventually (Metric.ball_mem_nhds _ (half_pos he))
  let T := S ∩ F ⁻¹' Metric.ball (F 2) (ε/2)
  refine ⟨f '' T, image_mem_map (inter_mem hm h), ?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb',rfl⟩
  have h1 : dist (F a) (F 2) < ε/2 := ha.2
  have h2 : dist (F b) (F 2) < ε/2 := hb'.2
  rw [Real.dist_eq,abs_lt] at h1 h2
  rw [Real.dist_eq]
  rcases le_total a b with hab|hab
  · rw [abs_sub_comm]
    exact lt_of_le_of_lt (control hs hf hF hb ha.1 hb'.1 hab) (by linarith)
  · exact lt_of_le_of_lt (control hs hf hF hb hb'.1 ha.1 hab) (by linarith)

def w (i : Fin 3) := deriv (cumulative model i)
def total (t : ℝ) := ∑ i, w i t
def cdf (t : ℝ) := ∑ i, cumulative model i t

theorem w_nonneg (i : Fin 3) (t : ℝ) : 0 ≤ w i t := by
  have hm : Monotone (cumulative model i) := by
    intro a b hab
    exact setIntegral_mono_set (integrable_g _ _).integrableOn
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall (Iic_subset_Iic.mpr hab))
  exact hm.deriv_nonneg


theorem kernel_cont {m : ℝ} (hm : m < 1) : ContinuousAt K m := by
  let f := fun a => kernel (min a ((m+1)/2))
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f kernel
    apply Continuous.inv₀ (by fun_prop)
    intro p
    apply (sqrt_pos.mpr _).ne'
    have h := min_le_right p.1 ((m+1)/2)
    have ht : min p.1 ((m+1)/2) < 1 := by linarith
    by_cases hs : sin p.2 ^ 2 = 0
    · simp [hs]
    nlinarith [mul_lt_mul_of_pos_right ht (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hs)), sin_sq_add_cos_sq p.2, sq_nonneg (cos p.2), sq_nonneg (sin p.2),
      mul_le_mul_of_nonneg_right h (sq_nonneg (sin p.2))]
  apply (continuous_parametric_integral_of_continuous (μ := volume) hf
    (isCompact_Icc (a := (0:ℝ)) (b := π/2))).continuousAt.congr
  filter_upwards [gt_mem_nhds (show m < (m+1)/2 by linarith)] with a ha
  simp only [K,f,min_eq_left (le_of_lt ha), integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]

theorem g_cont {u : ℝ} (hu : u ≠ 0) (h : |u| < 1) : ContinuousAt EqualDensity.g u := by
  have ha : ContinuousAt (fun x : ℝ => |x|) u := continuous_abs.continuousAt
  have hp := abs_pos.mpr hu
  have hm : (1-|u|)/(1+|u|) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hk := (kernel_cont hm).comp (f := fun x : ℝ => (1-|x|)/(1+|x|))
    (x := u) (by fun_prop (disch := positivity))
  have hc : ContinuousAt (fun x => formula |x|) u :=
    hk.div (by fun_prop) (by positivity)
  apply hc.congr
  filter_upwards [ha.eventually (gt_mem_nhds h)] with x hx
  exact (ite_eq_left hx).symm

/-- Summing the weighted laws gives the unweighted CDF before differentiating. -/
theorem cdf_eq (u : ℝ) : cdf (2+u) = ∫ v in Iic u, EqualDensity.g v := by
  let μ := dirichlet (shape model)
  let := dirichlet_prob _ (shape_pos model)
  have hi (i : Fin 3) : Integrable (fun p => p i) μ := by
    refine (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
    filter_upwards [dirichlet_simplex model] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (hp.1 i), ← hp.2]
    exact Finset.single_le_sum (fun j _ => (hp.1 j).le) (Finset.mem_univ i)
  have h : Z model ⁻¹' Iic (2+u) =ᵐ[μ] D ⁻¹' Iic u := by
    filter_upwards [dirichlet_simplex model] with p hp
    have hs := hp.2
    norm_num [Z,D,model,Fin.sum_univ_succ, Fin.val_succ] at hs ⊢
    constructor <;> intro <;> linarith
  unfold cdf
  simp_rw [cumulative, g_density model _ measurableSet_Iic]
  rw [← integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  calc
    _ = ∫ _ in D ⁻¹' Iic u, (1:ℝ) ∂μ := by
      rw [← setIntegral_congr_set h]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (dirichlet_simplex model)] with p hp using hp.2
    _ = (law (Iic u)).toReal := by
      rw [setIntegral_const, smul_eq_mul,mul_one, law,
        Measure.map_apply (show Measurable D by unfold D; fun_prop) measurableSet_Iic]
      simp [μ,Measure.real,show shape model = α by ext; simp [shape,model,α]]
    _ = _ := by
      rw [law, projection, withDensity_apply _ measurableSet_Iic]
      simp_rw [← raw_value]
      exact (integral_toReal (f := raw) (measurable_section.lintegral_prod_right.aemeasurable)
        (ae_restrict_of_ae (ae_lt_top (show Measurable raw from measurable_section.lintegral_prod_right) (by
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← projection]
          exact measure_ne_top law _)))).symm

variable (b : OrthonormalBasis (Index model) ℝ (Space model))

include b in
theorem cdf_deriv {d : Gap 3} {t : ℝ} (ht : t ∈ angles model d) :
    HasDerivAt cdf (total t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  exact (cumulative_diff model b i (by simpa [z] using lam_sub_z_ne_zero (unit_region ht) i)).hasDerivAt

include b in
theorem density_sum {u : ℝ} (hu : u ≠ 0) (h : |u| < 1)
    {d : Gap 3} (ht : 2+u ∈ angles model d) :
    total (2+u) = EqualDensity.g u := by
  have hi : Integrable EqualDensity.g := by
    rw [show EqualDensity.g = fun u => (raw u).toReal from funext fun u => (raw_value u).symm]
    apply integrable_toReal_of_lintegral_ne_top (show Measurable raw from
      measurable_section.lintegral_prod_right).aemeasurable
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← projection]
    exact measure_ne_top law _
  have hd := (intervalIntegral.integral_hasDerivAt_right (a := 0) hi.intervalIntegrable
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter (g_cont hu h)).const_add
      (∫ v in Iic 0, EqualDensity.g v)
  have he : HasDerivAt (fun t => cdf (2+t)) (total (2+u)) u := by
    simpa [Function.comp_def] using (cdf_deriv b ht).comp u ((hasDerivAt_id' u).const_add 2)
  apply he.unique
  apply hd.congr_of_eventuallyEq
  filter_upwards with v
  rw [cdf_eq, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  ring

def leftGap : Gap 3 := ⟨0,1,rfl⟩
def rightGap : Gap 3 := ⟨1,2,rfl⟩

include b in
/-- Near 2 the two exterior denominators stay at least 1/2 away from zero. -/
theorem edge {L : Filter ℝ} [L.NeBot] (hl : L ≤ 𝓝 2)
    {d : Gap 3} (hd : angles model d ∈ L) (i : Fin 3) (hi : i ≠ 1) :
    ∃ v, Tendsto (w i) L (𝓝 v) := by
  let S := angles model d ∩ Ioo (3/2:ℝ) (5/2)
  have hS : Convex ℝ S := (convex_Ioo _ _).inter (convex_Ioo _ _)
  refine side_limit (F := cdf) (dF := total) (df := angularRhs model i) hS
    (fun _ ht => equation4 b i ht.1) (fun _ ht => cdf_deriv b ht.1) ?_
    (continuous_finsetSum _ (fun i _ => cumulative_cont model i))
    hl (inter_mem hd (hl (Ioo_mem_nhds (by norm_num) (by norm_num))))
  intro t ht
  have ha : 0 ≤ w i t := w_nonneg i t
  have hb : w i t ≤ total t := Finset.single_le_sum (f := fun j => w j t)
    (fun j _ => w_nonneg j t) (Finset.mem_univ i)
  have hc : 1/2 ≤ |model.lam i - t| := by
    rw [le_abs]
    fin_cases i
    · right; norm_num [model]; linarith [ht.2.1]
    · exact (hi rfl).elim
    · left; norm_num [model]; linarith [ht.2.2]
  have hm : (model.mult i : ℝ) = 1 := by simp [model]
  have hn : (model.n : ℝ) = 3 := by norm_num [Spectrum.n,model]
  rw [angularRhs,hm,hn,abs_div,div_le_iff₀ (by linarith : 0 < |model.lam i-t|)]
  change |1/2 * total t - (3/2-1)*w i t| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc (ha.trans hb)]

def M (x : ℝ) (i : Fin 3) (u : ℝ) := (moments model b).M i x (x*(2+u))

theorem M_value {x u : ℝ} (hx : 0 < x) {d : Gap 3} (ht : 2+u ∈ angles model d)
    (i : Fin 3) : M b x i u = ChiSq.density 3 x * w i (2+u) := by
  have hr : (x,x*(2+u)) ∈ region model d := by
    refine ⟨hx, ?_, ?_⟩
    · rw [mul_comm x]
      exact mul_lt_mul_of_pos_right ht.1 hx
    · rw [mul_comm x]
      exact mul_lt_mul_of_pos_right ht.2 hx
  rw [M, M_eq b hr, smoothM, mul_div_cancel_left₀ _ hx.ne',
    show model.n = 3 by norm_num [Spectrum.n,model]]
  rfl

def Side (x : ℝ) (L : Filter ℝ) : Prop :=
    (∃ a, Tendsto (M b x 0) L (𝓝 a)) ∧
    (∃ c, Tendsto (M b x 2) L (𝓝 c)) ∧
    Tendsto (fun u => M b x 1 u / log |u|) L (𝓝 (-ChiSq.density 3 x / (2*π)))

theorem M_side {x : ℝ} (hx : 0 < x) {L : Filter ℝ} [L.NeBot] (hl : L ≤ 𝓝[≠] 0)
    {d : Gap 3} (hd : ∀ᶠ u in L, 2+u ∈ angles model d) : Side b x L := by
  have ht : Tendsto (fun u : ℝ => 2+u) L (𝓝 2) := by
    simpa using (tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)).const_add (2:ℝ)
  have he (i : Fin 3) (hi : i ≠ 1) : ∃ a, Tendsto (M b x i) L (𝓝 a) := by
    obtain ⟨v,hv⟩ := edge b (L := map (fun u : ℝ => 2+u) L) ht (d := d) hd i hi
    refine ⟨_, ((tendsto_map'_iff.mp hv).const_mul (ChiSq.density 3 x)).congr' ?_⟩
    filter_upwards [hd] with u hu using (M_value b hx hu i).symm
  obtain ⟨a,ha⟩ := he 0 (by decide)
  obtain ⟨c,hc⟩ := he 2 (by decide)
  refine ⟨⟨a,ha⟩,⟨c,hc⟩,?_⟩
  have hn : Tendsto (fun u => log |u|) L atBot := by
    simp only [log_abs]
    exact tendsto_log_nhdsNE_zero.mono_left hl
  have hv := (((log_ratio.mono_left hl).const_mul (ChiSq.density 3 x)).sub
    (ha.div_atBot hn)).sub (hc.div_atBot hn)
  rw [sub_zero,sub_zero,← mul_div_assoc,mul_neg_one] at hv
  apply hv.congr'
  filter_upwards [hd, hl self_mem_nhdsWithin,
    hl (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos))] with u hu h0 h1
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h1
  rw [← density_sum b h0 h1 hu, M_value b hx hu, M_value b hx hu, M_value b hx hu]
  simp [total, Fin.sum_univ_succ]
  ring

/-- Both one-sided statements refer to the original, uneliminated M components. -/
theorem central {x : ℝ} (hx : 0 < x) :
    Side b x (𝓝[<] 0) ∧ Side b x (𝓝[>] 0) := by
  constructor
  · apply M_side b hx (nhdsLT_le_nhdsNE _) (d := leftGap)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with u hu h
    change u < 0 at hu
    norm_num [angles,model,leftGap]
    constructor <;> linarith
  · apply M_side b hx (nhdsGT_le_nhdsNE _) (d := rightGap)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with u hu h
    change 0 < u at hu
    norm_num [angles,model,rightGap]
    constructor <;> linarith

end HGM.CentralLog
