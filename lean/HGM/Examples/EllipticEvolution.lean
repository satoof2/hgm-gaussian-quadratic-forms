module
public import HGM.Examples.ThreeFixedY
public import HGM.Regularity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import HGM.Examples.EqualDensity
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace HGM.Elliptic
set_option maxHeartbeats 1200000

def m (t : ℝ) := 1 - exp (-t)
def q (t u : ℝ) := √(1 - m t * sin u ^ 2)
def k (t u : ℝ) := (q t u)⁻¹
def K (t : ℝ) := ∫ u in (0:ℝ)..π/2, k t u
def E (t : ℝ) := ∫ u in (0:ℝ)..π/2, q t u
def de (t u : ℝ) := -(1-m t)*sin u^2/(2*q t u)
def dk (t u : ℝ) := (1-m t)*sin u^2/(2*q t u^3)

theorem pos (t u : ℝ) : 0 < 1 - m t * sin u ^ 2 := by
  unfold m
  by_cases h : sin u = 0
  · simp [h]
  nlinarith [mul_pos (exp_pos (-t)) (sq_pos_of_ne_zero h), sin_sq_add_cos_sq u, sq_nonneg (cos u)]

theorem qp (t u : ℝ) : 0 < q t u := sqrt_pos.2 (pos t u)
theorem qc : Continuous (Function.uncurry q) := by unfold Function.uncurry q m; fun_prop
theorem kc : Continuous (Function.uncurry k) := qc.inv₀ fun p => (qp p.1 p.2).ne'
theorem dm (t : ℝ) : HasDerivAt m (1-m t) t := by
  convert ((hasDerivAt_id' t).neg.exp.const_sub 1) using 1 <;> first | rfl | simp [m]

theorem dq (t u : ℝ) : HasDerivAt (fun r => q r u) (de t u) t := by
  convert (((dm t).mul_const (sin u ^ 2)).const_sub 1).sqrt (pos t u).ne' using 1 <;> try rfl
  unfold de q
  ring

theorem dkin (t u : ℝ) : HasDerivAt (fun r => k r u) (dk t u) t := by
  convert (dq t u).inv (qp t u).ne' using 1 <;> try rfl
  unfold dk de
  field_simp [(qp t u).ne']

private theorem diff {f g : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry f))
    (d : Continuous (Function.uncurry g)) (e : ∀ y t, HasDerivAt (fun r => f r t) (g y t) y)
    (x : ℝ) : HasDerivAt (fun r => ∫ t in (0:ℝ)..π/2, f r t)
      (∫ t in (0:ℝ)..π/2, g x t) x := by
  have cf (r : ℝ) : Continuous (f r) := c.comp (continuous_const.prodMk continuous_id)
  have cg (r : ℝ) : Continuous (g r) := d.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := x-1) (b := x+1) |>.prod
    (isCompact_uIcc (a := (0:ℝ)) (b := π/2))).exists_bound_of_continuousOn d.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => M)
    (Icc_mem_nhds (show x-1 < x by linarith) (show x < x+1 by linarith))
    (Eventually.of_forall fun r => (cf r).aestronglyMeasurable)
    ((cf x).intervalIntegrable 0 (π/2)) (cg x).aestronglyMeasurable
    (ae_of_all volume fun t ht r hr => hM (r,t) ⟨hr,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ fun t _ r _ => e r t)).2

theorem dec : Continuous (Function.uncurry de) := by
  unfold Function.uncurry de
  apply Continuous.div
  · unfold m; fun_prop
  · exact continuous_const.mul qc
  · intro p; exact mul_ne_zero (by norm_num) (qp _ _).ne'

theorem dkc : Continuous (Function.uncurry dk) := by
  unfold Function.uncurry dk
  apply Continuous.div
  · unfold m; fun_prop
  · exact continuous_const.mul (qc.pow 3)
  · intro p; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (qp _ _).ne')

theorem K_eq (t : ℝ) : K t = EqualDensity.K (m t) := by
  rw [K, intervalIntegral.integral_of_le (by positivity), EqualDensity.K,
    setIntegral_congr_set Ioo_ae_eq_Ioc]
  rfl

theorem initial : K 0 = π/2 ∧ E 0 = π/2 ∧ HasDerivAt K (π/8) 0 ∧
    HasDerivAt E (-(π/8)) 0 := by
  have a := diff kc dkc dkin 0
  have b := diff qc dec dq 0
  simp [dk, de, q, m, intervalIntegral.integral_div, integral_sin_sq,
    intervalIntegral.integral_neg, neg_mul] at a b
  refine ⟨by simp [K,k,q,m], by simp [E,q,m], ?_, ?_⟩
  · convert a using 1 <;> first | rfl | ring
  · convert b using 1 <;> first | rfl | ring

theorem qs (t u : ℝ) : q t u ^ 2 = 1 - m t * sin u ^ 2 := sq_sqrt (pos t u).le

theorem mp {t : ℝ} (ht : 0 < t) : 0 < m t := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

theorem E_dot {t : ℝ} (ht : 0 < t) :
    HasDerivAt E ((1-m t)*(E t-K t)/(2*m t)) t := by
  have a : Continuous (q t) := qc.comp (continuous_const.prodMk continuous_id)
  have b : Continuous (k t) := kc.comp (continuous_const.prodMk continuous_id)
  convert diff qc dec dq t using 1 <;> try rfl
  rw [E,K, ← intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u _
  unfold k de
  field_simp [(qp t u).ne', (mp ht).ne']
  rw [qs]
  ring

private theorem correction (t u : ℝ) :
    HasDerivAt (fun z => m t * (sin z * cos z) / q t z)
      (q t u - (1-m t)*k t u - 2*m t*dk t u) u := by
  have a := (((Real.hasDerivAt_sin u).pow 2).const_mul (m t)).const_sub 1
  have b := ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)).const_mul (m t)
  convert b.div (a.sqrt (pos t u).ne') (qp t u).ne' using 1 <;> try rfl
  unfold k dk
  change _ = (_ * q t u - _ * (_ / (2 * q t u))) / q t u ^ 2
  field_simp [(qp t u).ne']
  simp only [Pi.mul_apply]
  ring_nf
  simp only [show q t u ^ 4 = (q t u ^ 2)^2 by ring, qs,
    show cos u ^ 2 = 1 - sin u ^ 2 by linarith [sin_sq_add_cos_sq u]]
  ring

theorem K_dot {t : ℝ} (ht : 0 < t) :
    HasDerivAt K ((E t-(1-m t)*K t)/(2*m t)) t := by
  have a : Continuous (q t) := qc.comp (continuous_const.prodMk continuous_id)
  have b : Continuous (k t) := kc.comp (continuous_const.prodMk continuous_id)
  have c : Continuous (dk t) := dkc.comp (continuous_const.prodMk continuous_id)
  have d := (a.sub (continuous_const.mul b : Continuous (fun z => (1-m t)*k t z)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π/2) (fun u _ => correction t u)
    ((d.sub (continuous_const.mul c)).intervalIntegrable _ _)
  erw [intervalIntegral.integral_sub (d.intervalIntegrable _ _)
    (((continuous_const (y := 2*m t)).mul c).intervalIntegrable _ _),
    intervalIntegral.integral_sub (a.intervalIntegrable _ _)
      (((continuous_const (y := 1-m t)).mul b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [cos_pi_div_two, sin_zero, mul_zero, zero_mul, zero_div, sub_zero] at h
  convert diff kc dkc dkin t using 1 <;> try rfl
  rw [div_eq_iff (by have := mp ht; positivity), K, E]
  linarith
open HGM.Normal HGM.Normal.Direction HGM.Examples.Three HGM.EqualDensity

def s (t : ℝ) := (1-m t)/(1+m t)
def xp (y t : ℝ) := y/(2+s t)
def xm (y t : ℝ) := y/(2-s t)
def T (t : ℝ) := ∫ z in s t..1, formula z

theorem sr {t : ℝ} (ht : 0 < t) : s t ∈ Ioo (0:ℝ) 1 := by
  have h := mp ht
  have j : 0 < 1-m t := by simp [m, exp_pos]
  exact ⟨div_pos j (by positivity), (div_lt_one (by positivity : 0 < 1+m t)).2 (by linarith)⟩

theorem ds {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (-2*(1-m t)/(1+m t)^2) t := by
  have h := mp ht
  convert ((dm t).const_sub 1).div ((dm t).const_add 1) (by positivity) using 1 <;> try rfl
  ring

theorem fc {z : ℝ} (hz : 0 < z) : ContinuousAt formula z := by
  let v := fun x : ℝ => 1-(1-x)/(1+x)
  have vp (x : ℝ) (hx : 0 < x) : 0 < v x :=
    sub_pos.mpr ((div_lt_one (by positivity : 0 < 1+x)).2 (by linarith))
  have vc : ContinuousAt v z := by unfold v; fun_prop (disch := positivity)
  have kc' : Continuous K :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' kc _ _
  have a := kc'.continuousAt.comp (vc.log (vp z hz).ne').neg
  apply ContinuousAt.congr (a.div (continuousAt_const.mul
    (continuousAt_const.add continuousAt_id).sqrt) (by positivity : π*√(1+z) ≠ 0))
  filter_upwards [lt_mem_nhds hz] with x hx
  change K (-log (v x)) / _ = _
  rw [K_eq, m, neg_neg, exp_log (vp x hx)]
  simp [v, formula]

theorem fi {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : IntervalIntegrable formula volume z 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hz.2.le]
  exact fun x hx => (fc (hz.1.trans_le hx.1)).continuousWithinAt

theorem tailDiff {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ∫ u in x..1, formula u) (-formula z) z := by
  have c : ContinuousOn formula (Ioi 0) := fun _ h => (fc h).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_left (fi hz)
    (c.stronglyMeasurableAtFilter isOpen_Ioi _ hz.1) (fc hz.1)

theorem T_dot {t : ℝ} (ht : 0 < t) :
    HasDerivAt T (-deriv s t * (K t / (π*√(1+s t)))) t := by
  have h := mp ht
  have hq := (sr ht).1
  have j : (1-s t)/(1+s t) = m t := by
    rw [div_eq_iff (by positivity)]
    unfold s
    field_simp
    ring
  convert (tailDiff (sr ht)).comp t (ds ht) using 1 <;> try rfl
  rw [(ds ht).deriv, formula, j, K_eq]
  ring

theorem tail_eq {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    law.real (Ioi z) = ∫ u in z..1, formula u := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.2.le).mp (fi hz)
  rw [intervalIntegral.integral_of_le hz.2.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    integral_eq_lintegral_of_nonneg_ae _ (hi.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable,
    measureReal_def, density_law, withDensity_apply _ measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  · congr 1
    apply lintegral_congr
    intro u
    by_cases h : z < u
    · have hu := hz.1.trans h
      simp [indicator, h, EqualDensity.g, abs_of_pos hu, apply_ite ENNReal.ofReal]
    · simp [indicator, h]
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo)] with u hu
    have hp := hz.1.trans hu.1
    have hn := ENNReal.toReal_nonneg (a := raw u)
    rw [raw_value, EqualDensity.g, abs_of_pos hp, ite_eq_left hu.2] at hn
    exact hn

theorem H_eq (z : ℝ) : H model z = law.real (Iic (z-2)) := by
  have hm : Measurable D := by unfold D; fun_prop
  rw [H, law, measureReal_def, measureReal_def, Measure.map_apply hm measurableSet_Iic,
    ← show shape model = α by ext; simp [shape,model,α]]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [dirichlet_simplex model] with w hw
  have e := hw.2
  simp only [mem_preimage, mem_Iic, Z, D, Fin.sum_univ_succ] at e ⊢
  norm_num [model, Fin.val_succ] at *
  constructor <;> intro h <;> linarith

theorem sides {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    H model (2+z) = 1 - (∫ u in z..1, formula u) ∧
    H model (2-z) = ∫ u in z..1, formula u := by
  rw [← tail_eq hz, H_eq, H_eq, add_sub_cancel_left, show 2-z-2 = -z by ring]
  constructor
  · rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  · have a : law {z} = 0 := by
      rw [density_law]
      exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
    rw [measureReal_def, measureReal_def]
    congr 1
    conv_lhs => rw [← symmetric, Measure.map_apply measurable_neg measurableSet_Iic]
    rw [show Neg.neg ⁻¹' Iic (-z) = Ici z by ext; simp, ← Ioi_union_left,
      measure_union (by simp [disjoint_left]; grind) (measurableSet_singleton _), a, add_zero]

theorem HC {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (H model) (2+z) ∧ ContinuousAt (H model) (2-z) := by
  have c := (tailDiff hz).continuousAt
  constructor
  · have a : ContinuousAt (fun x : ℝ => x-2) (2+z) := by fun_prop
    have h := a.tendsto
    rw [show 2+z-2 = z by ring] at h
    have j : ContinuousAt (fun x => ∫ u in x-2..1, formula u) (2+z) := by
      simpa [ContinuousAt, Function.comp_def] using c.tendsto.comp h
    apply ContinuousAt.congr ((continuousAt_const (y := (1:ℝ))).sub j)
    filter_upwards [h (isOpen_Ioo.mem_nhds hz)] with x hx
    simpa using (sides (z := x-2) hx).1.symm
  · have a : ContinuousAt (fun x : ℝ => 2-x) (2-z) := by fun_prop
    have h := a.tendsto
    rw [show 2-(2-z) = z by ring] at h
    have j : ContinuousAt (fun x => ∫ u in 2-x..1, formula u) (2-z) := by
      simpa [ContinuousAt, Function.comp_def] using c.tendsto.comp h
    apply j.congr
    filter_upwards [h (isOpen_Ioo.mem_nhds hz)] with x hx
    simpa using (sides (z := 2-x) hx).2.symm

abbrev Basis := OrthonormalBasis (Index model) ℝ (Space model)
variable (b : Basis)
def L (y t : ℝ) := F model b (xp y t) y
def C (y : ℝ) := F model b y y
def Rinc (y t : ℝ) := F model b (xm y t) y - C b y

theorem dim : model.n = 3 := by norm_num [model, Spectrum.n, Fin.sum_univ_succ]

theorem LR_dot {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (L b y) (deriv (xp y) t * ChiSq.density 3 (xp y t) * (1-T t)) t ∧
    HasDerivAt (Rinc b y) (deriv (xm y) t * ChiSq.density 3 (xm y t) * T t) t := by
  have h := sr ht
  have a : 0 < 2+s t := by linarith [h.1]
  have d : 0 < 2-s t := by linarith [h.2]
  have ap : 0 < xp y t := div_pos hy a
  have dp : 0 < xm y t := div_pos hy d
  have da : DifferentiableAt ℝ (xp y) t :=
    (differentiableAt_const y).div ((ds ht).differentiableAt.const_add _) a.ne'
  have dd : DifferentiableAt ℝ (xm y) t :=
    (differentiableAt_const y).div ((ds ht).differentiableAt.const_sub _) d.ne'
  have ea : y / xp y t = 2+s t := by unfold xp; field_simp
  have ed : y / xm y t = 2-s t := by unfold xm; field_simp
  have fa := F_diff model b (y := y) dim ap (ea.symm ▸ (HC h).1)
  have fd := F_diff model b (y := y) dim dp (ed.symm ▸ (HC h).2)
  rw [ea, (sides h).1, ← p_eq ap] at fa
  rw [ed, (sides h).2, ← p_eq dp] at fd
  constructor
  · convert fa.comp t da.hasDerivAt using 1 <;> first | rfl | unfold T; ring
  · convert (fd.comp t dd.hasDerivAt).sub_const (C b y) using 1 <;> first | rfl | unfold T; ring

theorem bounds (v : Space model) :
    X model b v ≤ Y model b v ∧ Y model b v ≤ 3 * X model b v := by
  have hp (i : Fin 3) : 0 ≤ R model b i v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [X, Y, Fin.sum_univ_succ]
  norm_num [model, Fin.val_succ] at *
  constructor <;> linarith [hp 0, hp 1, hp 2]

theorem start (y : ℝ) :
    T 0 = 0 ∧ L b y 0 = (chi 3).real (Iic (y/3)) ∧ Rinc b y 0 = 0 := by
  have he : event model b (y/3) y = X model b ⁻¹' Iic (y/3) := by
    ext v
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    change X model b v ≤ y/3 at h
    linarith [(bounds b v).2]
  refine ⟨by simp [T,s,m], ?_, by norm_num [Rinc,C,xm,s,m]⟩
  rw [L, show xp y 0 = y/3 by norm_num [xp,s,m], F, he, ← congrArg chi dim, ← X_law model b,
    measureReal_def, measureReal_def, Measure.map_apply (measurable_X model b) measurableSet_Iic]

theorem plateau {x y : ℝ} (h : y ≤ x) : F model b x y = C b y := by
  have e : event model b x y = event model b y y := by
    ext v
    exact ⟨fun hv => ⟨(bounds b v).1.trans hv.2, hv.2⟩, fun hv => ⟨hv.1.trans h,hv.2⟩⟩
  rw [C, F, F, e]

theorem s_limit : Tendsto s atTop (𝓝 0) := by
  have a : Tendsto m atTop (𝓝 1) := by
    simpa [m] using! tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  simpa [s] using! (a.const_sub 1).div (a.const_add 1) (by norm_num)

theorem connect (y : ℝ) :
    Tendsto (L b y) atTop (𝓝 (F model b (y/2) y)) ∧
    Tendsto (Rinc b y) atTop (𝓝 (F model b (y/2) y - C b y)) ∧
    C b y = F model b (y/2) y - (F model b (y/2) y - C b y) ∧
    ∀ t, F model b (xm y t) y = C b y + Rinc b y t := by
  have hc : Continuous (fun x => F model b x y) :=
    (continuous_F model b).comp (continuous_id'.prodMk continuous_const)
  apply match_limits (A := fun x => F model b x y) (l := xp y) (r := xm y)
    (C := C b y) (q := y/2) hc.continuousAt
  · exact tendsto_const_nhds.div (by simpa using s_limit.const_add 2) (by norm_num)
  · exact tendsto_const_nhds.div (by simpa using s_limit.const_sub 2) (by norm_num)

theorem recover {y l r : ℝ} (hl : Tendsto (L b y) atTop (𝓝 l))
    (hr : Tendsto (Rinc b y) atTop (𝓝 r)) :
    C b y = l-r ∧ ∀ t, F model b (xm y t) y = l-r + Rinc b y t := by
  obtain ⟨a,d,e,f⟩ := connect b y
  rw [tendsto_nhds_unique hl a, tendsto_nhds_unique hr d]
  exact ⟨e, fun t => by rw [← e, f t]⟩

end HGM.Elliptic
