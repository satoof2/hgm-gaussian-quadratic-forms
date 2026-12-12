module
public import HGM.Examples.ThreeDensity
public import HGM.Direction.Identities

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter HGM.Normal HGM.Normal.Direction
open scoped Topology
namespace HGM.Examples.Three
set_option maxHeartbeats 800000

def p (x : ℝ) := √(x/(2*π))*exp (-x/2)
def h (x : ℝ) := (1/x-1)/2
def H (s : Spectrum 3) (z : ℝ) := (dirichlet (shape s)).real {w | Z s w ≤ z}

variable (s : Spectrum 3) (b : OrthonormalBasis (Index s) ℝ (Space s))

theorem radialF (x y : ℝ) :
    F s b x y = ∫ r in Ioc 0 x, ChiSq.density s.n r * H s (y/r) := by
  let := chi_prob (n_pos s)
  let := dirichlet_prob _ (shape_pos s)
  let E := {q : ℝ × (Fin 3 → ℝ) | q.1 ≤ x ∧ Z s q.2 ≤ y/q.1}
  have he : MeasurableSet E := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le ((measurable_Z s).comp measurable_snd) (measurable_const.div measurable_fst))
  have hi := integral_prod (E.indicator (fun _ => (1:ℝ)))
    ((integrable_const _).indicator he) (μ := chi s.n) (ν := dirichlet (shape s))
  rw [← X_W_law s b, integral_map ((measurable_X s b).prodMk (measurable_W s b)).aemeasurable
    (measurable_const.indicator he).aestronglyMeasurable] at hi
  trans ∫ _ in event s b x y, (1:ℝ) ∂standard (Index s)
  · simp [F]
  rw [← radial_density, radial, ← integral_indicator measurableSet_Iic,
    ← integral_indicator (measurable_event s b x y)]
  refine Eq.trans ?_ (hi.trans ?_)
  · apply integral_congr_ae
    filter_upwards [X_pos s b] with w hw
    simp [E, event, indicator, Z_W, div_le_div_iff_of_pos_right hw]
    congr 1
  · apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    by_cases hr : r ≤ x
    · simp only [E, indicator, mem_ofPred_eq, hr, true_and, mem_Iic, ite_true]
      exact (integral_indicator (measurableSet_le (measurable_Z s) measurable_const)
        (f := fun _ => (1:ℝ))).trans (by simp [H])
    · simp [E, indicator, hr]

variable {x y d L r : ℝ}

theorem p_diff (hx : 0 < x) : HasDerivAt p (h x * p x) x := by
  have hd := (((hasDerivAt_id' x).div_const (2*π)).sqrt (by positivity)).mul
    (((hasDerivAt_id' x).neg.div_const 2).exp)
  convert hd using 1 <;> try rfl
  unfold h p
  have he := Real.sq_sqrt (show 0 ≤ x/(2*π) by positivity)
  field_simp
  field_simp at he
  simp only [Pi.neg_apply, neg_div]
  linear_combination (exp (-(x/2))) * he

theorem p_eq (hx : 0 < x) : ChiSq.density 3 x = p x := by
  have hg : Gamma (3/2) = 1/2 * √π := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
      Gamma_one_half_eq]
  unfold ChiSq.density ProbabilityTheory.gammaPDFReal p
  rw [ite_eq_left hx.le]
  push_cast
  rw [hg, show (3/2:ℝ)-1 = 1/2 by norm_num, ← sqrt_eq_rpow,
    show (3/2:ℝ) = 1/2+1 by norm_num, rpow_add (by norm_num : (0:ℝ)<1/2), rpow_one,
    ← sqrt_eq_rpow, Real.sqrt_div hx.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  ring_nf

theorem F_diff (hn : s.n = 3) (hx : 0 < x) (hc : ContinuousAt (H s) (y/x)) :
    HasDerivAt (fun t => F s b t y) (p x * H s (y/x)) x := by
  have hm : Monotone (H s) := by
    let := dirichlet_prob _ (shape_pos s)
    exact fun _ _ h => measureReal_mono (fun _ hw => le_trans hw h)
  let f := fun t => ChiSq.density 3 t * H s (y/t)
  have hf : Measurable f := (ProbabilityTheory.measurable_gammaPDFReal _ _).mul
    (hm.measurable.comp (by fun_prop))
  have hi : IntervalIntegrable f volume 0 x := by
    let := dirichlet_prob _ (shape_pos s)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    apply (ChiSq.integrable_density (by decide : 0 < 3)).mono_set Ioc_subset_Ioi_self |>.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp : 0 ≤ p t := by unfold p; positivity
    have hu : H s (y/t) ≤ 1 := measureReal_le_one
    simp only [f, norm_mul, Real.norm_eq_abs, p_eq ht.1, abs_of_nonneg hp,
      abs_of_nonneg (show 0 ≤ H s (y/t) from measureReal_nonneg)]
    exact mul_le_of_le_one_right hp hu
  have hc' : ContinuousAt f x := by
    refine ((p_diff hx).continuousAt.mul (hc.comp (f := fun t => y/t)
      (continuousAt_const.div continuousAt_id hx.ne'))).congr ?_
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [f, p_eq ht]
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hc'
  rw [show f x = _ from congrArg (· * H s (y/x)) (p_eq hx)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [radialF, hn, intervalIntegral.integral_of_le ht.le]

def scale (d L r x : ℝ) := p x / (π * √(d*(L-r)))
def V (d L : ℝ) (R : ℝ → ℝ) (x : ℝ) := scale d L (R x) x * K (param d L (R x))
def U (s : Spectrum 3) (y x : ℝ) := p x * H s (y/x)
def dz (y x : ℝ) := -y/x^2

theorem U_diff (hx : 0 < x) (R : ℝ → ℝ)
    (hg : HasDerivAt (H s) (g d L (R x)) (y/x)) :
    HasDerivAt (U s y) (h x * U s y x + dz y x * V d L R x) x := by
  have hz : HasDerivAt (fun t => y/t) (dz y x) x := by
    simpa [dz, Pi.div_def] using! (hasDerivAt_const x y).div (hasDerivAt_id' x) hx.ne'
  convert (p_diff hx).mul (hg.comp x hz) using 1
  · rfl
  · simp only [U, V, scale, g, Function.comp_apply]
    ring



theorem match_limits {A l r : ℝ → ℝ} {q C : ℝ}
    (ha : ContinuousAt A q) (hl : Tendsto l atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 q)) :
    Tendsto (fun t => A (l t)) atTop (𝓝 (A q)) ∧
    Tendsto (fun t => A (r t) - C) atTop (𝓝 (A q - C)) ∧
    C = A q - (A q - C) ∧ ∀ t, A (r t) = C + (A (r t) - C) :=
  ⟨ha.tendsto.comp hl, (ha.tendsto.comp hr).sub_const C, by ring, fun _ => by ring⟩

def dm (d L r v : ℝ) := v * L * (L-d) / (d*(L-r)^2)
def k (x L r v : ℝ) := h x + v/(2*(L-r))
variable {R : ℝ → ℝ} {v : ℝ}

theorem param_diff (hr : 0 < R x) (hd : R x < d) (hl : d < L)
    (hv : HasDerivAt R v x) :
    HasDerivAt (fun t => param d L (R t)) (dm d L (R x) v) x := by
  have h := hr.trans hd
  have h' := hd.trans hl
  convert (hv.mul_const (L-d)).div ((hv.const_sub L).const_mul d) (by positivity) using 1
  · rfl
  · unfold dm
    field_simp
    ring

theorem time_change (hd : 0 < d) (hl : d < L) {t : ℝ} (ht : 0 < t) :
    let R := fun u => d*(1-exp (-u))
    deriv (fun u => param d L (R u)) t / (1-param d L (R t)) =
      (L-d)/(L-d+d*exp (-t)) := by
  intro R
  have hp := exp_pos (-t)
  have he : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr : 0 < R t := by unfold R; positivity
  have hu : R t < d := by unfold R; nlinarith
  have hv : HasDerivAt R (d*exp (-t)) t := by
    simpa [R] using! ((((hasDerivAt_id' t).neg.exp).const_sub 1).const_mul d)
  rw [(param_diff hr hu hl hv).deriv]
  have hL := hd.trans hl
  have hm : 1-param d L (R t) ≠ 0 := sub_ne_zero.mpr (param_mem hr hu hl).2.ne'
  rw [div_eq_iff hm]
  unfold dm param R
  have he' : 0 < L-d*(1-exp (-t)) := sub_pos.mpr (hu.trans hl)
  field_simp
  ring

theorem join_fixed (y B a c : ℝ) (hb : 0 < B) (C : ℝ) :
    let l := fun t => y/(B+(c-B)*exp (-t))
    let r := fun t => y/(B-(B-a)*exp (-t))
    let A := fun x => F s b x y
    Tendsto (fun t => A (l t)) atTop (𝓝 (A (y/B))) ∧
    Tendsto (fun t => A (r t) - C) atTop (𝓝 (A (y/B) - C)) ∧
    C = A (y/B) - (A (y/B) - C) ∧ ∀ t, A (r t) = C + (A (r t) - C) := by
  have he := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hc : Continuous (fun x => F s b x y) :=
    (continuous_F s b).comp (continuous_id'.prodMk continuous_const)
  apply match_limits hc.continuousAt
  · exact tendsto_const_nhds.div (by simpa using
      (tendsto_const_nhds (x := B)).add (he.const_mul (c-B))) hb.ne'
  · exact tendsto_const_nhds.div (by simpa using
      (tendsto_const_nhds (x := B)).sub (he.const_mul (B-a))) hb.ne'

theorem scale_diff (hx : 0 < x) (hr : 0 < R x) (hd : R x < d) (hl : d < L)
    (hv : HasDerivAt R v x) :
    HasDerivAt (fun t => scale d L (R t) t) (k x L (R x) v * scale d L (R x) x) x := by
  have hd' := hr.trans hd
  have hl' := hd.trans hl
  have hu := ((hv.const_sub L).const_mul d).sqrt (by positivity)
  convert (p_diff hx).div (hu.const_mul π) (by positivity) using 1
  · rfl
  · unfold scale k
    have he := Real.sq_sqrt (show 0 ≤ d*(L-R x) by positivity)
    field_simp
    rw [mul_comm d (L-R x)] at he
    rw [he]
    ring

def J (D : ℝ → ℝ) (d L : ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  scale d L (R x) x * D (param d L (R x))

theorem VJ_diff (hx : 0 < x) (hr : 0 < R x) (hd : R x < d) (hl : d < L)
    (hv : HasDerivAt R v x) (D : ℝ → ℝ)
    (hk : ∀ m ∈ Ioo (0:ℝ) 1, HasDerivAt K ((D m/(1-m)-K m)/(2*m)) m)
    (he : ∀ m ∈ Ioo (0:ℝ) 1, HasDerivAt D ((D m-K m)/(2*m)) m) :
    let m := param d L (R x)
    let w := dm d L (R x) v / (2*m)
    HasDerivAt (V d L R) (k x L (R x) v * V d L R x +
      w*(J D d L R x/(1-m)-V d L R x)) x ∧
    HasDerivAt (J D d L R) (k x L (R x) v * J D d L R x +
      w*(J D d L R x-V d L R x)) x := by
  have hm := param_mem hr hd hl
  have hM := param_diff hr hd hl hv
  have hs := scale_diff hx hr hd hl hv
  dsimp only
  constructor
  · convert hs.mul ((hk _ hm).comp x hM) using 1
    · rfl
    · simp only [Function.comp_apply, J, V]
      ring
  · convert hs.mul ((he _ hm).comp x hM) using 1
    · rfl
    · simp only [Function.comp_apply, J, V]
      ring

theorem branches (hx : 0 < x) (a c y : ℝ) :
    HasDerivAt (fun t => y/t-a) (dz y x) x ∧
    HasDerivAt (fun t => c-y/t) (-dz y x) x := by
  have hz : HasDerivAt (fun t => y/t) (dz y x) x := by
    simpa [dz, Pi.div_def] using! (hasDerivAt_const x y).div (hasDerivAt_id' x) hx.ne'
  exact ⟨hz.sub_const a, hz.const_sub c⟩

theorem rational_factors (hr : 0 < r) (hd : r < d) (hl : d < L) (v : ℝ) :
    0 < L-r ∧ 0 < param d L r ∧ 0 < 1-param d L r ∧
    dm d L r v / (2*param d L r) = v*L/(2*r*(L-r)) ∧
    dm d L r v / (2*param d L r) / (1-param d L r) = v*d/(2*r*(d-r)) := by
  have hm := param_mem hr hd hl
  have h := hr.trans hd
  have h' := hd.trans hl
  have hL := h.trans hl
  refine ⟨sub_pos.mpr h', hm.1, sub_pos.mpr hm.2, ?_, ?_⟩
  · unfold dm param
    field_simp
  · rw [div_eq_iff (sub_pos.mpr hm.2).ne']
    unfold dm param
    field_simp
    ring

end HGM.Examples.Three
