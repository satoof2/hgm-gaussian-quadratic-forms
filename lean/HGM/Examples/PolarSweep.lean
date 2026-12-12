module
public import HGM.Fourier.Spline
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter HGM.Normal HGM.Normal.Simplex
open scoped Topology
namespace HGM.Examples.Polar
set_option maxHeartbeats 1000000

def model (m : ℕ) : Spectrum 2 where
  two_le := le_rfl
  lam := ![1,3]
  pos := by intro i; fin_cases i <;> norm_num
  ordered := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  mult := ![1,m+1]
  mult_pos := by intro i; fin_cases i <;> simp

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

def h (t : ℝ) := 1 + 2*sin t^2
theorem hp (t : ℝ) : 0 < h t := by unfold h; positivity

theorem angular {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, f (Z (model 0) w) ∂dirichlet (shape (model 0))) =
    2/π * ∫ t in (0:ℝ)..π/2, f (h t) := by
  rw [beta _ (shape_pos (model 0)) (f := fun w => f (Z (model 0) w)) (hf.comp (measurable_Z _)), ← intervalIntegral.integral_const_mul]
  have d (t : ℝ) : HasDerivAt (fun x => sin x ^ 2) (2*sin t*cos t) t := by
    simpa [Pi.pow_def] using (hasDerivAt_sin t).pow 2
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := π/2) (g := fun u => B (shape (model 0)) u *
      f (Z (model 0) (weights (fun _ : Fin 1 => u)))) (by fun_prop)
    (fun t _ => d t) (by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)]
      intro t ht
      exact mul_nonneg (mul_nonneg (by norm_num) (sin_pos_of_pos_of_lt_pi ht.1
        (by linarith [ht.2,pi_pos])).le) (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩).le)
  simp only [sin_zero, sin_pi_div_two, one_pow, zero_pow (by decide : 2 ≠ 0)] at sub
  rw [← sub, intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  have bz : B (shape (model 0)) (sin t ^ 2) = 1/π * ((cos t)⁻¹ * (sin t)⁻¹) := by
    unfold B
    rw [Fourier.Spline.beta_check]
    norm_num [shape, model, show (1:ℝ)/2 + 1/2 = 1 by norm_num, Gamma_one_half_eq,
      show (1:ℝ)/2 - 1 = -(1/2) by norm_num, show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t], Real.rpow_neg (sq_nonneg _),
      ← Real.sqrt_eq_rpow, sqrt_sq hc.le, sqrt_sq hs.le, Real.mul_self_sqrt pi_pos.le]
    positivity
  have ze : Z (model 0) (weights (fun _ : Fin 1 => sin t ^ 2)) = h t := by
    simp [Z,model,Simplex.weights,Fin.sum_univ_two,h]; ring
  simp only [Function.comp_apply, bz, ze]
  field_simp


abbrev Basis (m : ℕ) := OrthonormalBasis (Index (model m)) ℝ (Space (model m))

theorem expect (m : ℕ) (b : Basis m) (x y : ℝ) :
    F (model m) b x y = ∫ w, Direction.radial (model m) (fun _ => 1)
      (min x (y / Z (model m) w)) ∂dirichlet (shape (model m)) := by
  let := chi_prob (n_pos (model m))
  have hm : Measurable (fun t : ℝ => Direction.radial (model m) (fun _ => 1) (min x (y/t))) :=
    (Direction.radial_cont _ (integrable_const _)).measurable.comp (by fun_prop)
  rw [Direction.F_integral]
  simpa [Direction.radial, setIntegral_const] using Direction.total_pairing (model m) hm

def C (x : ℝ) := 1 - exp (-x/2)
theorem Cd (x : ℝ) : HasDerivAt C (exp (-x/2)/2) x := by
  convert! (((hasDerivAt_id' x).neg.div_const 2).exp.const_sub 1) using 1
  simp only [Pi.neg_apply]; ring

theorem radial2 {x : ℝ} (hx : 0 ≤ x) :
    Direction.radial (model 0) (fun _ => 1) x = C x := by
  rw [Direction.radial_density, ← intervalIntegral.integral_of_le hx]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ => Cd t) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [show C 0 = 0 by simp [C], sub_zero] at e
  rw [← e]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx] at ht
  norm_num [ChiSq.density, gammaPDFReal, ht.1, Spectrum.n, model, Fin.sum_univ_two]
  ring_nf

theorem polar (b : Basis 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F (model 0) b x y = 2/π * ∫ t in (0:ℝ)..π/2, C (min x (y/h t)) := by
  let := chi_prob (n_pos (model 0))
  have hm : Measurable (fun t : ℝ => Direction.radial (model 0) (fun _ => 1) (min x (y/t))) :=
    (Direction.radial_cont _ (integrable_const _)).measurable.comp (by fun_prop)
  rw [expect, angular hm]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact radial2 (le_min hx (div_nonneg hy (hp t).le))


def alpha (x y : ℝ) := arccos (2-y/x)/2
def U (x y : ℝ) := exp (-x/2)*alpha x y/π
def D (x y : ℝ) := (y-x)*(3*x-y)
def Inside (x y : ℝ) := x < y ∧ y < 3*x
variable {x y : ℝ}

theorem Inside.pos (p : Inside x y) : 0 < x := by unfold Inside at p; linarith
theorem Inside.yp (p : Inside x y) : 0 < y := p.pos.trans p.1
theorem Inside.dp (p : Inside x y) : 0 < D x y := mul_pos (sub_pos.mpr p.1) (sub_pos.mpr p.2)
theorem Inside.ratio (p : Inside x y) : 2-y/x ∈ Ioo (-1:ℝ) 1 := by
  constructor <;> linarith [(lt_div_iff₀ p.pos).mpr (show 1*x < y by linarith [p.1]),
    (div_lt_iff₀ p.pos).mpr p.2]

theorem cut (p : Inside x y) : h (alpha x y) = y/x := by
  rw [h, sin_sq_eq_half_sub, alpha, mul_div_cancel₀ _ two_ne_zero,
    cos_arccos p.ratio.1.le p.ratio.2.le]
  ring

theorem hm : MonotoneOn h (Icc 0 (π/2)) := by
  intro t ht u hu e
  unfold h
  rw [sin_sq_eq_half_sub, sin_sq_eq_half_sub]
  linarith [cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2*t by linarith [ht.1])
    (show 2*u ≤ π by linarith [hu.2]) (by linarith)]

theorem splitF (b : Basis 0) (p : Inside x y) :
    F (model 0) b x y = 2/π * (alpha x y*C x +
      ∫ t in alpha x y..π/2, C (y/h t)) := by
  let a := alpha x y
  have ha : a ∈ Icc 0 (π/2) := ⟨div_nonneg (arccos_nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (arccos_le_pi _) (by norm_num)⟩
  have c : Continuous (fun t => C (min x (y/h t))) := by
    unfold C
    have : Continuous h := by unfold h; fun_prop
    fun_prop (disch := intro u; exact (hp u).ne')
  rw [polar b p.pos.le p.yp.le, ← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 a) (c.intervalIntegrable a (π/2))]
  congr 1
  apply congrArg₂ (· + ·)
  · have e : (∫ _t in (0:ℝ)..a, C x) = a*C x := by simp
    rw [← show (∫ _t in (0:ℝ)..a, C x) = alpha x y*C x from e]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha.1] at ht
    have L := hm (show t ∈ Icc 0 (π/2) from ⟨ht.1,ht.2.trans ha.2⟩) ha ht.2
    rw [show h a = y/x from cut p] at L
    dsimp only
    rw [min_eq_left (show x ≤ y/h t from (le_div_iff₀ (hp t)).mpr (by rw [mul_comm]; exact (le_div_iff₀ p.pos).mp L))]
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha.2] at ht
    have L := hm ha (show t ∈ Icc 0 (π/2) from ⟨ha.1.trans ht.1,ht.2⟩) ht.1
    rw [show h a = y/x from cut p] at L
    dsimp only
    rw [min_eq_right (show y/h t ≤ x from (div_le_iff₀ (hp t)).mpr (by rw [mul_comm]; exact (div_le_iff₀ p.pos).mp L))]

theorem ax (p : Inside x y) :
    HasDerivAt (fun t => alpha t y) (-y/(2*x*√(D x y))) x := by
  have dx := ((hasDerivAt_const x y).div (hasDerivAt_id' x) p.pos.ne').const_sub 2
  have e : √(1-(2-y/x)^2) = √(D x y)/x := by
    rw [show 1-(2-y/x)^2 = D x y/x^2 by unfold D; field_simp [p.pos.ne']; ring,
      Real.sqrt_div p.dp.le, sqrt_sq p.pos.le]
  have h1 := (hasDerivAt_arccos p.ratio.1.ne' p.ratio.2.ne).comp x dx
  convert! h1.div_const 2 using 1
  simp only [e]
  field_simp [p.pos.ne', (sqrt_pos.mpr p.dp).ne']
  ring

theorem Fx (b : Basis 0) (p : Inside x y) : HasDerivAt (fun t => F (model 0) b t y) (U x y) x := by
  have c : Continuous (fun t => C (y/h t)) := by
    unfold C
    have : Continuous h := by unfold h; fun_prop
    fun_prop (disch := intro u; exact (hp u).ne')
  have d := intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable (alpha x y) (π/2))
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => 2/π * (alpha t y*C t +
      ∫ u in alpha t y..π/2, C (y/h u)))
  · convert! (((ax p).mul (Cd x)).add (d.comp x (ax p))).const_mul (2/π) using 1
    rw [cut p, div_div_cancel₀ p.yp.ne']
    unfold U; ring
  · filter_upwards [gt_mem_nhds p.1, lt_mem_nhds (show y/3 < x by linarith [p.2])] with t a b'
    exact splitF b ⟨a,by linarith⟩



def Xs (y t : ℝ) := y/(2+cos t)
def V (y t : ℝ) := y*sin t/(2+cos t)^2
def q (y t : ℝ) := exp (-Xs y t/2)/(2*π)
def u (y t : ℝ) := (π-t)*q y t
def G (b : Basis 0) (y t : ℝ) := F (model 0) b (Xs y t) y

theorem den (t : ℝ) : 0 < 2+cos t := by linarith [neg_one_le_cos t]

theorem angle (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) π) :
    alpha (Xs y t) y = (π-t)/2 := by
  rw [alpha, Xs, div_div_cancel₀ hy.ne', show 2-(2+cos t) = -cos t by ring,
    arccos_neg, arccos_cos ht.1 ht.2]

theorem sweep (b : Basis 0) (hy : 0 < y) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) π) :
    HasDerivAt (G b y) (V y t*u y t) t ∧
    HasDerivAt (u y) (-V y t*u y t/2-q y t) t ∧
    HasDerivAt (q y) (-V y t*q y t/2) t := by
  have h1 := strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (Ioo_subset_Icc_self ht) ht.1
  have h2 := strictAntiOn_cos (Ioo_subset_Icc_self ht)
    (show π ∈ Icc (0:ℝ) π from ⟨pi_pos.le,le_rfl⟩) ht.2
  rw [cos_zero] at h1
  rw [cos_pi] at h2
  have p : Inside (Xs y t) y := by
    unfold Inside Xs
    rw [div_lt_iff₀ (den t), ← mul_div_assoc, lt_div_iff₀ (den t)]
    constructor <;> nlinarith
  have d : HasDerivAt (Xs y) (V y t) t := by
    convert! (hasDerivAt_const t y).div ((hasDerivAt_cos t).const_add 2) (den t).ne' using 1
    unfold V; ring
  have dq : HasDerivAt (q y) (-V y t*q y t/2) t := by
    convert! ((d.neg.div_const 2).exp.div_const (2*π)) using 1
    simp only [q, Pi.neg_apply]; ring
  refine ⟨?_,?_,dq⟩
  · convert! (Fx b p).comp t d using 1
    rw [U, angle hy (Ioo_subset_Icc_self ht)]
    unfold u q; ring
  · convert! ((hasDerivAt_id' t).const_sub π).mul dq using 1
    unfold u; ring

theorem initial (b : Basis 0) (hy : 0 < y) :
    G b y 0 = 1-exp (-y/6) ∧ u y 0 = π*q y 0 ∧ u y π = 0 := by
  refine ⟨?_,by simp [u],by simp [u]⟩
  rw [G, Xs, cos_zero, show (2:ℝ)+1=3 by norm_num, polar b (by positivity) hy.le]
  have e : (∫ t in (0:ℝ)..π/2, C (min (y/3) (y/h t))) =
      ∫ _t in (0:ℝ)..π/2, C (y/3) := by
    apply intervalIntegral.integral_congr
    intro t _
    have l : h t ≤ 3 := by unfold h; nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
    dsimp only
    rw [min_eq_left (div_le_div_of_nonneg_left hy.le (hp t) l)]
  rw [e, intervalIntegral.integral_const, smul_eq_mul, C, show -(y/3)/2 = -y/6 by ring]
  field_simp; ring

def state (b : Basis 0) (y t : ℝ) := (G b y t,u y t,q y t)

theorem limits (b : Basis 0) (y : ℝ) :
    Tendsto (state b y) (𝓝[>] 0) (𝓝 (state b y 0)) ∧
    Tendsto (state b y) (𝓝[<] π) (𝓝 (state b y π)) := by
  have c : Continuous (Xs y) := continuous_const.div (by fun_prop) (fun t => (den t).ne')
  have g : Continuous (G b y) := (continuous_F (model 0) b).comp (c.prodMk continuous_const)
  have e : Continuous (state b y) := by unfold state u q; fun_prop
  exact ⟨e.continuousWithinAt,e.continuousWithinAt⟩

end HGM.Examples.Polar
