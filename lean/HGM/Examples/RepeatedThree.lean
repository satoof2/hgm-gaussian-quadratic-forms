module
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import HGM.Fourier.Spline
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import HGM.Regularity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter HGM.Normal HGM.Normal.Simplex
open scoped Topology
namespace HGM.Examples.RepeatedThree
set_option maxHeartbeats 1000000

def model : Spectrum 2 where
  two_le := le_rfl
  lam := ![1,3]
  pos := by intro i; fin_cases i <;> norm_num
  ordered := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  mult := ![1,2]
  mult_pos := by intro i; fin_cases i <;> simp

-- One-dimensional simplex chart, following Examples.Polar.beta.
def B (a : E 2) (t : ℝ) :=
  (ENNReal.ofReal (Simplex.density a (fun _ => t))).toReal

theorem beta (a : E 2) (ha : ∀ i, 0 < a i) {f : E 2 → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂dirichlet a) = ∫ t in (0:ℝ)..1, B a t * f (weights (fun _ : Fin 1 => t)) := by
  have hm : Measurable (weights (n := 1)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [Simplex.weights] <;> fun_prop
  have hd : Measurable (fun u => ENNReal.ofReal (Simplex.density a u)) := by
    unfold Simplex.density
    fun_prop
  rw [dirichlet_density a ha, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have ms : MeasurableSet (simplex (n := 1)) := by
    unfold simplex
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).comp hm)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator ms,
    ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with u
  have e : u = fun _ => u 0 := by ext i; fin_cases i; rfl
  have m : u ∈ simplex ↔ u 0 ∈ Ioo (0:ℝ) 1 := by
    simp [simplex, Simplex.weights, Fin.forall_fin_succ]; tauto
  change _ = (Ioo (0:ℝ) 1).indicator _ (u 0)
  by_cases h : u ∈ simplex
  · rw [indicator_of_mem h, indicator_of_mem (m.mp h)]
    simp only [B, smul_eq_mul, ← e]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt m.mpr h)]

abbrev s := model
abbrev Basis := OrthonormalBasis (Index s) ℝ (Space s)

theorem angular {f : E 2 → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂dirichlet (shape s)) =
    ∫ t in (0:ℝ)..1, f ![t^2,1-t^2] := by
  rw [beta _ (shape_pos s) hf]
  have d (t : ℝ) : HasDerivAt (fun x => 1-x^2) (-(2*t)) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := 1) (g := fun u => B (shape s) u * f (weights (fun _ : Fin 1 => u)))
    (by fun_prop) (fun t _ => d t) (by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      intro t ht
      linarith [ht.1])
  norm_num at sub
  rw [intervalIntegral.integral_symm, ← sub, neg_neg,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := ht.1
  have bz : B (shape s) (1-t^2) = 1/2 * t⁻¹ := by
    unfold B
    rw [Fourier.Spline.beta_check]
    norm_num [shape, s, model, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
      show (1:ℝ)/2 - 1 = -(1/2) by norm_num, Real.rpow_neg (sq_nonneg _),
      ← Real.sqrt_eq_rpow, sqrt_sq ht0.le, Gamma_one_half_eq]
    rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_one_half_eq, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  have we : weights (fun _ : Fin 1 => 1-t^2) = ![t^2,1-t^2] := by
    ext i; fin_cases i <;> simp [Simplex.weights]
  simp only [bz, we]
  field_simp

def coord (b : Basis) (v : Space s) := b.repr v ⟨0,(0 : Fin 1)⟩ / √(X s b v)

theorem abs_coord (b : Basis) (v : Space s) : |coord b v| = √(W s b v 0) := by
  rw [W, Real.sqrt_div (by unfold R; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change |b.repr v ⟨0,(0 : Fin 1)⟩ / √(X s b v)| =
    √(∑ j : Fin 1, (b.repr v ⟨0,j⟩)^2) / _
  simp [abs_div, abs_of_nonneg (sqrt_nonneg _), sqrt_sq_eq_abs]

theorem independent (b : Basis) :
    IndepFun (fun v => √(X s b v)) (fun v => |coord b v|) (standard (Index s)) := by
  simp_rw [abs_coord]
  exact (X_W_indep s b).comp Real.continuous_sqrt.measurable
    (Real.continuous_sqrt.measurable.comp (measurable_pi_apply 0))

theorem uniform (b : Basis) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ v, f |coord b v| ∂standard (Index s)) = ∫ t in (0:ℝ)..1, f t := by
  have hm : Measurable (fun w : E 2 => f (√(w 0))) := by fun_prop
  have h := angular hm
  rw [← W_law s b, integral_map (measurable_W s b).aemeasurable hm.aestronglyMeasurable] at h
  simp_rw [abs_coord]
  refine h.trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [sqrt_sq ht.1.le]

theorem symmetry (b : Basis) :
    (standard (Index s)).map (fun v => (X s b v, coord b v)) =
    (standard (Index s)).map (fun v => (X s b v, -coord b v)) := by
  let e : Space s ≃ₗᵢ[ℝ] Space s := LinearIsometryEquiv.neg ℝ
  have hm : Measurable (fun v => (X s b v, coord b v)) := by
    unfold coord
    have := measurable_X s b
    fun_prop
  conv => lhs; rw [← (invariant e).map_eq, Measure.map_map hm e.continuous.measurable]
  congr 1
  ext v <;> simp [e, coord, X_eq, neg_div]

def q (x : ℝ) := exp (-x/2) / √(2*π)
def p (x : ℝ) := √x * q x

theorem density {x : ℝ} (hx : 0 < x) : ChiSq.density s.n x = p x := by
  have hn : s.n = 3 := by norm_num [s, model, Spectrum.n, Fin.sum_univ_two]
  rw [ChiSq.density, gammaPDFReal, ite_eq_left hx.le, hn, p, q]
  push_cast
  rw [show (3:ℝ)/2 - 1 = 1/2 by norm_num, show (3:ℝ)/2 = 1/2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_one_half_eq,
    Real.rpow_add_one (by norm_num : (1:ℝ)/2 ≠ 0), ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    sqrt_div zero_le_one, sqrt_one, sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    show -(1/2*x) = -x/2 by ring]
  field_simp

theorem mass {x y : ℝ} (hx : 0 < x) (hl : y/3 < x) (hu : x < y) :
    (∑ i, cumulative s i (y/x)) = 1 - √((3*x-y)/(2*x)) := by
  let T := Z s ⁻¹' Iic (y/x)
  have mt : MeasurableSet T := measurable_Z s measurableSet_Iic
  let _ := dirichlet_prob _ (shape_pos s)
  have hi (i : Fin 2) : IntegrableOn (fun w => w i) T (dirichlet (shape s)) := by
    apply Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (measurable_pi_apply i).aestronglyMeasurable (M := 1)
    filter_upwards [ae_restrict_of_ae (dirichlet_simplex s)] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (hw.1 i), ← hw.2]
    exact Finset.single_le_sum (f := w) (fun j _ => (hw.1 j).le) (Finset.mem_univ i)
  simp_rw [cumulative, g_density s _ measurableSet_Iic]
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_indicator mt, angular (by fun_prop)]
  let a := √((3*x-y)/(2*x))
  have ha : 0 ≤ a := sqrt_nonneg _
  have hv : 0 ≤ (3*x-y)/(2*x) := div_nonneg (by linarith) (by positivity)
  have he : a^2 = (3*x-y)/(2*x) := sq_sqrt hv
  have hd : a ≤ 1 := by nlinarith [(div_lt_iff₀ (by positivity : 0 < 2*x)).mpr (show 3*x-y < 1*(2*x) by linarith)]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hh : (∫ t in Ioc (0:ℝ) 1, (Ici a).indicator (fun _ => (1:ℝ)) t) = 1-a := by
    rw [← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Ici,
      show Icc (0:ℝ) 1 ∩ Ici a = Icc a 1 by ext; simp; grind, setIntegral_const]
    simp [Real.volume_real_Icc, hd]
  refine Eq.trans ?_ hh
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have eq : ![t^2,1-t^2] ∈ T ↔ a ≤ t := by
    simp [T, Z, s, model, Fin.sum_univ_two]
    rw [le_div_iff₀ hx]
    have ee := (eq_div_iff (by positivity : 2*x ≠ 0)).mp he
    constructor
    · intro h
      by_contra! h'
      nlinarith [mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith [ht.1] : -a < t) h') hx]
    · intro h
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) hx.le]
  simp [indicator, eq, Fin.sum_univ_two]

theorem Fx (b : Basis) {x y : ℝ} (hl : y/3 < x) (hu : x < y) :
    HasDerivAt (fun u => F s b u y) (p x * (1 - √((3*x-y)/(2*x)))) x := by
  have hx : 0 < x := by linarith
  have reg : (x,y) ∈ region s ⟨0,1,rfl⟩ :=
    ⟨hx, by change 1*x < y; linarith, by change y < 3*x; linarith⟩
  have d := partials b reg
  have h := sum_T d
  simp_rw [T_factor b _ hx, ← Finset.mul_sum, mass hx hl hu, density hx] at h
  have eq : dx (F s b) x y = p x * (1 - √((3*x-y)/(2*x))) :=
    mul_left_cancel₀ hx.ne' (by rw [← h, mul_assoc])
  rw [← eq]
  exact d.Fx

def x (y t : ℝ) := y/3 + t^2
def rhs (y t : ℝ) := 2*t*(p (x y t) - √(3/2)*t*q (x y t))

theorem xd (y t : ℝ) : HasDerivAt (x y) (2*t) t := by
  convert! ((hasDerivAt_id' t).pow 2).const_add (y/3) using 1
  norm_num

theorem qd (y t : ℝ) : HasDerivAt (fun u => q (x y u)) (-t*q (x y t)) t := by
  convert! (((xd y t).neg.div_const 2).exp.div_const (√(2*π))) using 1
  simp only [q, Pi.neg_apply]
  ring

theorem pd {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (fun u => p (x y u)) (t*(1/x y t - 1)*p (x y t)) t := by
  have hx : 0 < x y t := by unfold x; positivity
  convert! ((xd y t).sqrt hx.ne').mul (qd y t) using 1
  unfold p
  field_simp
  rw [sq_sqrt hx.le]
  ring

theorem Fd (b : Basis) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (hu : x y t < y) :
    HasDerivAt (fun u => F s b (x y u) y) (rhs y t) t := by
  have hl : y/3 < x y t := by unfold x; nlinarith
  have hx : 0 < x y t := by unfold x; positivity
  convert! (Fx b hl hu).comp t (xd y t) using 1
  rw [show (3*x y t-y)/(2*x y t) = 3/2*t^2 / x y t by field_simp; unfold x; ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2), sqrt_sq ht.le]
  unfold rhs p
  field_simp

theorem system (b : Basis) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (hu : x y t < y) :
    HasDerivWithinAt (fun u => F s b (x y u) y) (rhs y t) (Ici 0) t ∧
    HasDerivAt (fun u => p (x y u)) (t*(1/x y t - 1)*p (x y t)) t ∧
    HasDerivAt (fun u => q (x y u)) (-t*q (x y t)) t := by
  refine ⟨?_, pd hy t, qd y t⟩
  rcases ht.eq_or_lt with h|h
  · subst t
    let T := {u | 0 < u ∧ x y u < y}
    have hT : T ∈ 𝓝[>] (0:ℝ) := inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((show Continuous (x y) by unfold x; fun_prop).continuousAt
        (gt_mem_nhds hu)))
    have hc := (continuous_F s b).comp (show Continuous (fun u => (x y u,y)) by unfold x; fun_prop)
    simp only [Function.comp_def] at hc
    have hr : Continuous (rhs y) := by unfold rhs p q x; fun_prop
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := T)
      (fun u h => (Fd b hy h.1 h.2).differentiableAt.differentiableWithinAt)
      hc.continuousWithinAt hT ?_
    apply (hr.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.congr'
    filter_upwards [hT] with u h
    exact (Fd b hy h.1 h.2).deriv.symm
  · exact (Fd b hy h hu).hasDerivWithinAt

theorem initial (b : Basis) (y : ℝ) :
    F s b (x y 0) y = (chi 3).real (Iic (y/3)) ∧
    p (x y 0) = √(y/3)*q (y/3) ∧ q (x y 0) = q (y/3) := by
  rw [show x y 0 = y/3 by simp [x]]
  refine ⟨?_, rfl, rfl⟩
  have hn : s.n = 3 := by norm_num [s, model, Spectrum.n, Fin.sum_univ_two]
  have he : event s b (y/3) y = X s b ⁻¹' Iic (y/3) := by
    ext v
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    change X s b v ≤ y/3 at h
    simp only [X, Y, Fin.sum_univ_two] at h ⊢
    rw [show s.lam 0 = 1 by rfl, show s.lam 1 = 3 by rfl]
    have hn0 : 0 ≤ R s b 0 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  rw [F, he, ← hn, ← X_law s b, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_X s b) measurableSet_Iic]

end HGM.Examples.RepeatedThree
