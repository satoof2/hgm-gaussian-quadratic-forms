module
public import HGM.Examples.EllipticEvolution
public import HGM.Examples.ThreeFixedY

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter HGM.Normal HGM.Normal.Direction
open scoped Topology ENNReal
namespace HGM.Examples.Three
set_option maxHeartbeats 800000

variable {d L r : ℝ}

theorem g_contOn (hl : d < L) : ContinuousOn (g d L) (Ioo 0 d) := by
  intro r hr
  have hd := hr.1.trans hr.2
  have hR := sub_pos.mpr (hr.2.trans hl)
  have hc : ContinuousAt (param d L) r := by unfold param; fun_prop (disch := positivity)
  have hp := sub_pos.mpr (param_mem hr.1 hr.2 hl).2
  have hk : Continuous Elliptic.K :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' Elliptic.kc _ _
  have ha := hk.continuousAt.comp ((continuousAt_const.sub hc).log hp.ne').neg
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.congr (ha.div (continuousAt_const.mul
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).sqrt)
    (by positivity : π * √(d*(L-r)) ≠ 0))
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  change Elliptic.K (-log (1-param d L t)) / _ = _
  rw [Elliptic.K_eq, Elliptic.m, neg_neg, exp_log (sub_pos.mpr (param_mem ht.1 ht.2 hl).2)]
  simp [g, K, kernel, EqualDensity.K, EqualDensity.kernel, one_div]

private theorem local_diff (hl : d < L) (hr : r ∈ Ioo 0 d) (f : ℝ → ℝ)
    (inc : ∀ u v : ℝ, 0 < u → u < v → v < d →
      f v - f u = (∫⁻ t in Ioc u v, ENNReal.ofReal (g d L t)).toReal) :
    HasDerivAt f (g d L r) r := by
  obtain ⟨u, hu, hur⟩ := exists_between hr.1
  have hc := g_contOn hl
  have hi (v : ℝ) (hv : u < v) (hvd : v < d) :
      IntervalIntegrable (g d L) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv.le]
    exact hc.mono fun t ht => ⟨hu.trans_le ht.1, ht.2.trans_lt hvd⟩
  have h := intervalIntegral.integral_hasDerivAt_right (hi r hur hr.2)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (isOpen_Ioo.mem_nhds hr))
  apply (h.add_const (f u)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hur hr.2] with v hv
  change f v = (∫ t in u..v, g d L t) + f u
  rw [← sub_eq_iff_eq_add, inc u v hu hv.1 hv.2, intervalIntegral.integral_of_le hv.1.le,
    integral_eq_lintegral_of_nonneg_ae _ ((hi v hv.1 hv.2).1.aestronglyMeasurable)]
  exact ae_of_all _ fun t => div_nonneg (setIntegral_nonneg measurableSet_Ioo
    (fun a _ => by unfold kernel; positivity)) (by positivity)

variable (s : Spectrum 3)

private theorem shape_half (hn : s.n = 3) : shape s = half := by
  simp [Spectrum.n, Fin.sum_univ_succ] at hn
  have h0 := s.mult_pos 0
  have h1 := s.mult_pos 1
  have h2 := s.mult_pos 2
  funext i
  have hi : s.mult i = 1 := by fin_cases i <;> simp <;> omega
  simp [shape, half, hi]

private theorem H_inc (u v : ℝ) (huv : u ≤ v) :
    H s v - H s u = (dirichlet (shape s)).real {w | Z s w ∈ Ioc u v} := by
  let := dirichlet_prob _ (shape_pos s)
  rw [H, H, ← measureReal_sdiff (fun w hw => le_trans hw huv)
    (measurableSet_le (measurable_Z s) measurable_const)]
  congr 1
  ext w
  simp [and_comm]

private theorem coordZ (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    Z s w - s.lam 0 = (s.lam 1-s.lam 0)*w 1+(s.lam 2-s.lam 0)*w 2 ∧
    s.lam 2 - Z s w = (s.lam 2-s.lam 1)*w 1+(s.lam 2-s.lam 0)*w 0 := by
  simpa [Z, Fin.sum_univ_succ, add_assoc] using coords (s.lam 0) (s.lam 1) (s.lam 2) w hw

variable {z : ℝ}

theorem H_diff_lower (hn : s.n = 3) (hz : z ∈ Ioo (s.lam 0) (s.lam 1)) :
    HasDerivAt (H s) (g (s.lam 1-s.lam 0) (s.lam 2-s.lam 0) (z-s.lam 0)) z := by
  have hd := sub_pos.mpr (s.ordered (show (0:Fin 3) < 1 by decide))
  have hl := sub_lt_sub_right (s.ordered (show (1:Fin 3) < 2 by decide)) (s.lam 0)
  have h := local_diff hl (show z-s.lam 0 ∈ Ioo 0 (s.lam 1-s.lam 0) from
    ⟨sub_pos.mpr hz.1, sub_lt_sub_right hz.2 _⟩) (fun t => H s (s.lam 0+t)) (by
      intro u v hu huv hv
      rw [H_inc s _ _ (by linarith), measureReal_def, ← interval_law hd hl measurableSet_Ioc
        (fun t ht => ⟨hu.trans ht.1, ht.2.trans_lt hv⟩), ← shape_half s hn]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [dirichlet_simplex s] with w hw
      simp only [mem_Ioc, ← (coordZ s w hw.2).1]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith)
  simpa [Function.comp_def] using h.comp z ((hasDerivAt_id' z).sub_const (s.lam 0))

theorem H_diff_upper (hn : s.n = 3) (hz : z ∈ Ioo (s.lam 1) (s.lam 2)) :
    HasDerivAt (H s) (g (s.lam 2-s.lam 1) (s.lam 2-s.lam 0) (s.lam 2-z)) z := by
  have hd := sub_pos.mpr (s.ordered (show (1:Fin 3) < 2 by decide))
  have hl := sub_lt_sub_left (s.ordered (show (0:Fin 3) < 1 by decide)) (s.lam 2)
  have h := local_diff hl (show s.lam 2-z ∈ Ioo 0 (s.lam 2-s.lam 1) from
    ⟨sub_pos.mpr hz.2, sub_lt_sub_left hz.1 _⟩) (fun t => -H s (s.lam 2-t)) (by
      intro u v hu huv hv
      rw [neg_sub_neg, H_inc s _ _ (by linarith), measureReal_def,
        ← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← upper_law hd hl measurableSet_Ico
          (fun t ht => ⟨hu.trans_le ht.1, ht.2.trans hv⟩), ← shape_half s hn]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [dirichlet_simplex s] with w hw
      simp only [mem_Ioc, mem_Ico, ← (coordZ s w hw.2).2]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith)
  simpa [Function.comp_def, Pi.neg_def] using (h.comp z ((hasDerivAt_id' z).const_sub (s.lam 2))).neg


variable (b : OrthonormalBasis (Index s) ℝ (Space s)) {x y : ℝ}

theorem FU_lower (hn : s.n = 3) (hx : 0 < x) (hz : y/x ∈ Ioo (s.lam 0) (s.lam 1)) :
    HasDerivAt (fun t => F s b t y) (U s y x) x ∧
    HasDerivAt (U s y) (h x * U s y x + dz y x *
      V (s.lam 1-s.lam 0) (s.lam 2-s.lam 0) (fun t => y/t-s.lam 0) x) x := by
  have hg := H_diff_lower s hn hz
  exact ⟨F_diff s b hn hx hg.continuousAt, U_diff s hx _ hg⟩

theorem FU_upper (hn : s.n = 3) (hx : 0 < x) (hz : y/x ∈ Ioo (s.lam 1) (s.lam 2)) :
    HasDerivAt (fun t => F s b t y) (U s y x) x ∧
    HasDerivAt (U s y) (h x * U s y x + dz y x *
      V (s.lam 2-s.lam 1) (s.lam 2-s.lam 0) (fun t => s.lam 2-y/t) x) x := by
  have hg := H_diff_upper s hn hz
  exact ⟨F_diff s b hn hx hg.continuousAt, U_diff s hx _ hg⟩

end HGM.Examples.Three
