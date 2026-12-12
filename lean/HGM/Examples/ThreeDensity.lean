module
public import HGM.Simplex
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real HGM.Normal.Simplex
open scoped ENNReal
namespace HGM.Examples.Three
set_option maxHeartbeats 800000

def half : E 3 := fun _ => 1/2
def plane (u v : ℝ) := if 0 < u ∧ 0 < v ∧ 0 < 1-u-v then
  1 / (2*π*√(u*v*(1-u-v))) else 0
def slice (d L r u : ℝ) := (1/L) * plane u ((r-d*u)/L)

theorem coords (a b c : ℝ) (p : E 3) (hp : ∑ j, p j = 1) :
    (a*p 0+b*p 1+c*p 2)-a = (b-a)*p 1+(c-a)*p 2 ∧
    c-(a*p 0+b*p 1+c*p 2) = (c-b)*p 1+(c-a)*p 0 := by
  simp [Fin.sum_univ_succ] at hp
  constructor
  · linear_combination a * hp
  · linear_combination -c * hp

theorem swap :
    (Normal.dirichlet half).map (fun p => fun j => p (Equiv.swap (0:Fin 3) 2 j)) =
      Normal.dirichlet half := by
  let e := Equiv.swap (0:Fin 3) 2
  have : IsProbabilityMeasure (gammaMeasure (1/2) 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  have h := measurePreserving_piCongrLeft (fun _ : Fin 3 => gammaMeasure (1/2) 1) e
  unfold Normal.dirichlet half
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_map (by fun_prop) Normal.measurable_proportions,
    Measure.map_map Normal.measurable_proportions h.measurable]
  congr 1
  funext p j
  have he (a) : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e p a = p (e a) := by
    simpa [e, MeasurableEquiv.coe_piCongrLeft] using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e p (e a)
  simp only [Function.comp_apply, Normal.proportions, he]
  rw [Equiv.sum_comp e p]

theorem plane_eq (p : E 2) :
    simplex.indicator (density half) p = plane (p 0) (p 1) := by
  have he : p ∈ simplex ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < 1-p 0-p 1 := by
    simp [simplex, Fin.forall_fin_succ, weights, Fin.sum_univ_two, sub_sub]
    tauto
  by_cases h : p ∈ simplex
  · rw [indicator_of_mem h, plane, ite_eq_left (he.mp h)]
    obtain ⟨hu,hv,hw⟩ := he.mp h
    have ht : (1/2:ℝ)-1 = -(1/2) := by norm_num
    have hg : Gamma (1/2+1) = 1/2 * √π := by
      rw [Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0), Gamma_one_half_eq]
    simp [density, half, Fin.sum_univ_succ, Fin.prod_univ_succ, weights, ← sub_sub, -one_div]
    have hpow (x : ℝ) (hx : 0 < x) : x ^ ((1:ℝ)/2-1) = (√x)⁻¹ := by
      rw [ht, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
    rw [show 3*(1/2:ℝ) = 1/2+1 by ring, hg, Gamma_one_half_eq,
      hpow _ hw, hpow _ hu, hpow _ hv, sqrt_mul (mul_pos hu hv).le, sqrt_mul hu.le]
    field_simp
    nlinarith [Real.sq_sqrt pi_pos.le]
  · rw [indicator_of_notMem h, plane, ite_eq_right (mt he.mpr h)]

private theorem mp : Measurable (fun p : ℝ × ℝ => plane p.1 p.2) := by
  unfold plane
  apply Measurable.ite
  · simp only [ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_const (by fun_prop)))
  all_goals fun_prop

theorem project (d L : ℝ) (hL : 0 < L) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (d*p 1+L*p 2) ∂Normal.dirichlet half) =
      ∫⁻ r, (∫⁻ u, ENNReal.ofReal (slice d L r u)) * f r := by
  have hm : Measurable (weights (n := 2)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [weights] <;> fun_prop
  have hs : MeasurableSet (simplex (n := 2)) := by
    simp only [simplex, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp hm)
  have hd : Measurable (fun p : E 2 => ENNReal.ofReal (density half p)) := by
    unfold density
    fun_prop
  let F := fun p : ℝ × ℝ => ENNReal.ofReal (plane p.1 p.2) * f (d*p.1+L*p.2)
  have hF : Measurable F := mp.ennreal_ofReal.mul (hf.comp (by fun_prop))
  rw [dirichlet_density _ (fun _ => by norm_num [half]), lintegral_map (by fun_prop) hm,
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop), ← lintegral_indicator hs]
  trans ∫⁻ p : ℝ × ℝ, F p
  · rw [← (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
      (MeasurableEquiv.finTwoArrow.measurableEmbedding) F]
    apply lintegral_congr
    intro p
    change _ = ENNReal.ofReal (plane (p 0) (p 1)) * f (d*p 0+L*p 1)
    rw [← plane_eq]
    by_cases h : p ∈ simplex
    · rw [indicator_of_mem h, indicator_of_mem h]; rfl
    · simp [h]
  rw [Measure.volume_eq_prod, lintegral_prod F hF.aemeasurable]
  let G := fun u r => ENNReal.ofReal (slice d L r u) * f r
  have hG : Measurable (Function.uncurry G) := by
    have h : Measurable (fun p : ℝ × ℝ => plane p.1 ((p.2-d*p.1)/L)) :=
      mp.comp (show Measurable (fun p : ℝ × ℝ => (p.1,(p.2-d*p.1)/L)) by fun_prop)
    exact (measurable_const.mul h).ennreal_ofReal.mul (hf.comp measurable_snd)
  trans ∫⁻ u, ∫⁻ r, G u r
  · apply lintegral_congr
    intro u
    let v := fun r => (r-d*u)/L
    have he : v '' univ = univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => ⟨L*x+d*u, trivial, by simp [v, hL.ne']⟩⟩
    have hv : ∀ r ∈ univ, HasDerivWithinAt v (1/L) univ r :=
      fun r _ => (((hasDerivAt_id' r).sub_const (d*u)).div_const L).hasDerivWithinAt
    have hi : InjOn v univ := fun _ _ _ _ h =>
      sub_left_inj.mp (div_left_inj₀ hL.ne' |>.mp h)
    have hh := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hv hi
      (fun x => F (u,x))
    rw [he, setLIntegral_univ, setLIntegral_univ] at hh
    rw [hh]
    apply lintegral_congr
    intro r
    simp only [F, v, G, slice, abs_of_pos (one_div_pos.mpr hL),
      ENNReal.ofReal_mul (one_div_pos.mpr hL).le, mul_div_cancel₀ _ hL.ne', add_sub_cancel,
      mul_assoc]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  apply lintegral_congr
  intro r
  exact lintegral_mul_const _ (show Measurable (fun u => ENNReal.ofReal (slice d L r u)) from
    (measurable_const.mul (mp.comp (show Measurable (fun u : ℝ => (u,(r-d*u)/L)) by fun_prop))).ennreal_ofReal)


def param (d L r : ℝ) := r*(L-d)/(d*(L-r))
def kernel (m t : ℝ) := 1 / √(1-m*sin t^2)
def K (m : ℝ) := ∫ t in Ioo 0 (π/2), kernel m t
def g (d L r : ℝ) := K (param d L r) / (π * √(d*(L-r)))

variable {d L r : ℝ}

theorem param_mem (hr : 0 < r) (hd : r < d) (hl : d < L) : param d L r ∈ Ioo 0 1 := by
  have h := hr.trans hd
  have h' := hd.trans hl
  unfold param
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [mul_pos (show 0 < L by linarith) (sub_pos.mpr hd)])⟩

theorem rad_pos {m : ℝ} (hm : m ∈ Ioo 0 1) (t : ℝ) : 0 < 1-m*sin t^2 := by
  nlinarith [mul_nonneg hm.1.le (sq_nonneg (cos t)), sin_sq_add_cos_sq t,
    congrArg (m * ·) (sin_sq_add_cos_sq t), hm.2]

theorem angle (hr : 0 < r) (hd : r < d) (hl : d < L) {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    |r/d*(2*sin t*cos t)| * slice d L r (r/d*sin t^2) =
      kernel (param d L r) t / (π*√(d*(L-r))) := by
  have h := hr.trans hd
  have hL := h.trans hl
  have hR := hd.trans hl
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos],ht.2⟩)
  have hp := rad_pos (param_mem hr hd hl) t
  let u := r/d*sin t^2
  let v := (r-d*u)/L
  have hv : v = r/L*cos t^2 := by
    unfold v u
    field_simp
    nlinarith [sin_sq_add_cos_sq t]
  have hw : 1-u-v = (L-r)/L*(1-param d L r*sin t^2) := by
    unfold v u param
    field_simp
    ring
  have hu : 0 < u := by unfold u; positivity
  have hv' : 0 < v := by rw [hv]; positivity
  have hw' : 0 < 1-u-v := by rw [hw]; positivity
  rw [abs_of_pos (by positivity), slice, plane, ite_eq_left (show 0 < u ∧ 0 < v ∧ 0 < 1-u-v from
    ⟨hu,hv',hw'⟩), kernel]
  change _ * (1/L*(1/(2*π*√(u*v*(1-u-v))))) = _
  have he : √(u*v*(1-u-v)) =
      r/d/L*sin t*cos t * √(d*(L-r))*√(1-param d L r*sin t^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hp.le,
      Real.sq_sqrt (by positivity), hw, hv]
    unfold u
    field_simp
  rw [he]
  field_simp

theorem slice_eq (hr : 0 < r) (hd : r < d) (hl : d < L) :
    (∫⁻ u, ENNReal.ofReal (slice d L r u)) = ENNReal.ofReal (g d L r) := by
  have h := hr.trans hd
  have hL := h.trans hl
  have hR := hd.trans hl
  let f := fun t => r/d*sin t^2
  have mono : StrictMonoOn f (Icc 0 (π/2)) := by
    intro x hx y hy hxy
    have hsin := strictMonoOn_sin (show x ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [hx.1,pi_pos],hx.2⟩) ⟨by linarith [hy.1,pi_pos],hy.2⟩ hxy
    exact mul_lt_mul_of_pos_left (by nlinarith [sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])]) (by positivity : 0 < r/d)
  have him := (show Continuous f by unfold f; fun_prop).continuousOn.image_Ioo_of_strictMonoOn
    (by positivity : (0:ℝ) ≤ π/2) mono
  simp [f] at him
  have hf : ∀ t ∈ Ioo 0 (π/2), HasDerivWithinAt f (r/d*(2*sin t*cos t)) (Ioo 0 (π/2)) t := by
    intro t _
    simpa [f] using (((hasDerivAt_sin t).pow 2).const_mul (r/d)).hasDerivWithinAt
      (s := Ioo 0 (π/2))
  have hp := rad_pos (param_mem hr hd hl)
  have hc : Continuous (fun t => kernel (param d L r) t / (π*√(d*(L-r)))) :=
    (continuous_const.div (by fun_prop) (fun t => (sqrt_pos.2 (hp t)).ne')).div_const _
  have hi := hc.integrableOn_Icc (μ := volume) (a := 0) (b := π/2) |>.mono_set Ioo_subset_Icc_self
  rw [g, K, ← integral_div, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t => by
    unfold kernel; positivity))]
  trans ∫⁻ u in Ioo 0 (r/d), ENNReal.ofReal (slice d L r u)
  · rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Ioo 0 (r/d)
    · rw [indicator_of_mem hu]
    have hn : ¬ (0 < u ∧ 0 < (r-d*u)/L ∧ 0 < 1-u-(r-d*u)/L) := by
      rintro ⟨a,b,_⟩
      exact hu ⟨a,(lt_div_iff₀ h).mpr (by nlinarith [(div_pos_iff_of_pos_right hL).mp b])⟩
    rw [indicator_of_notMem hu, slice, plane, ite_eq_right hn, mul_zero, ENNReal.ofReal_zero]
  · rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf
      (mono.injOn.mono Ioo_subset_Icc_self)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← ENNReal.ofReal_mul (abs_nonneg _), angle hr hd hl ht]



theorem interval_law (hd : 0 < d) (hl : d < L) {t : Set ℝ} (ht : MeasurableSet t)
    (hs : t ⊆ Ioo 0 d) :
    (Normal.dirichlet half) {p | d*p 1+L*p 2 ∈ t} =
      ∫⁻ r in t, ENNReal.ofReal (g d L r) := by
  have h := project d L (hd.trans hl) (t.indicator (fun _ => 1)) (measurable_const.indicator ht)
  have he : (fun p : E 3 => t.indicator (fun _ => (1:ℝ≥0∞)) (d*p 1+L*p 2)) =
      {p : E 3 | d*p 1+L*p 2 ∈ t}.indicator (fun _ => 1) := by rfl
  rw [he, lintegral_indicator (show MeasurableSet {p : E 3 | d*p 1+L*p 2 ∈ t} from ht.preimage (show Measurable (fun p : E 3 => d*p 1+L*p 2)
    by fun_prop)), lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  rw [h, ← lintegral_indicator ht]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ t
  · rw [indicator_of_mem hr, indicator_of_mem hr, mul_one, slice_eq (hs hr).1 (hs hr).2 hl]
  · simp [hr]

theorem upper_law (hd : 0 < d) (hl : d < L) {t : Set ℝ} (ht : MeasurableSet t)
    (hs : t ⊆ Ioo 0 d) :
    (Normal.dirichlet half) {p | d*p 1+L*p 0 ∈ t} =
      ∫⁻ r in t, ENNReal.ofReal (g d L r) := by
  rw [← interval_law hd hl ht hs]
  conv_rhs => rw [← swap, Measure.map_apply (by fun_prop)
    (show MeasurableSet {p : E 3 | d*p 1+L*p 2 ∈ t} from ht.preimage (show Measurable (fun p : E 3 => d*p 1+L*p 2) by fun_prop))]
  simp [preimage, show Equiv.swap (0:Fin 3) 2 1 = 1 by decide]




theorem equal_spacing (s : ℝ) :
    g 1 2 (1-s) = K ((1-s)/(1+s)) / (π*√(1+s)) := by
  norm_num [g, param, show (2:ℝ)-(1-s) = 1+s by ring]

end HGM.Examples.Three
