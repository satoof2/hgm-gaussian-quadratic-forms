module
public import HGM.Examples.CdfLaplace
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section
open Matrix MeasureTheory Real Set Filter
open scoped Topology
namespace HGM.Examples.RotatedPair
open HGM.Examples.Exterior
set_option maxHeartbeats 1500000

def A : Mat 2 := !![1,0;0,2]
def B : Mat 2 := !![3/2,-√3/2;-√3/2,5/2]
def rot (s : ℝ) : Mat 2 := !![cos s,-sin s; sin s,cos s]
def D : Mat 2 := !![1,0;0,√2/2]
def V : Mat 2 := (√10)⁻¹ • !![2,-√2*√3;√2*√3,2]
def P := D * V
def m : ℝ := 3/4
def M : ℝ := 2

theorem rotated :
    B = rot (π/6) * !![(1:ℝ),0;0,3] * (rot (π/6))ᵀ ∧ A*B ≠ B*A := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B,rot,cos_pi_div_six,sin_pi_div_six,Matrix.mul_apply,Fin.sum_univ_two] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · intro he
    have h := congrArg (fun a : Mat 2 => a 0 1) he
    norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_two] at h
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]

theorem whitening : Dᵀ * A * D = 1 ∧ Vᵀ * V = 1 ∧
    Vᵀ * (Dᵀ * B * D) * V = !![m,0;0,M] ∧ 0 < m ∧ m < M := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h10 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  refine ⟨?_,?_,?_,by norm_num [m],by norm_num [m,M]⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,B,D,V,m,M,Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp <;> grind

theorem jacobian : A.det = 2 ∧ P.det = 1 / √2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h10 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  norm_num [P,det_mul,D,V,A,det_fin_two]
  field_simp
  grind

def h : ℝ := 3/4
def phase : ℂ := ⟨-1/20,-√2*√3/10⟩
def r := ‖phase‖
def δ := phase.arg
def C (s : ℝ) := cos (2*s-δ)
def H (s : ℝ) := h + r*C s
def slope (s : ℝ) := m + (M-m)*sin s^2
def ray (ρ s : ℝ) : Fin 2 → ℝ := ![ρ*cos s,ρ*sin s]

theorem amplitude : r = 1/4 := by
  unfold r
  rw [Complex.norm_def,Complex.normSq_apply]
  norm_num [phase]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/4)).mpr
  grind [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem angle (s : ℝ) : H s = 3/4 - cos (2*s)/20 - √2*√3*sin (2*s)/10 := by
  unfold H h C δ r
  rw [cos_sub,mul_add, mul_comm (cos _),mul_comm (sin _),← mul_assoc,← mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simp only [phase]
  ring

theorem forms (ρ s : ℝ) :
    Q A (P *ᵥ ray ρ s) = ρ^2 ∧ Q B (P *ᵥ ray ρ s) = ρ^2*slope s ∧
    Q 1 (P *ᵥ ray ρ s) = ρ^2*H s := by
  obtain ⟨ha,hv,hb,_⟩ := whitening
  have h1 : Pᴴ * A * P = 1 := by
    rw [P,conjTranspose_eq_transpose_of_trivial,transpose_mul,Matrix.mul_assoc _ _ A,
      Matrix.mul_assoc,← Matrix.mul_assoc _ D,ha,one_mul,hv]
  have h2 : Pᴴ * B * P = !![m,0;0,M] := by
    rw [P,conjTranspose_eq_transpose_of_trivial,transpose_mul,Matrix.mul_assoc _ _ B,
      Matrix.mul_assoc,← Matrix.mul_assoc _ D,← Matrix.mul_assoc,hb]
  have ht := sin_sq_add_cos_sq s
  rw [← congruence A P,← congruence B P,h1,h2,angle,cos_two_mul,sin_two_mul]
  refine ⟨?_,?_,?_⟩
  · simp [Q,ray,dotProduct,Fin.sum_univ_two]
    linear_combination ρ^2 * ht
  · simp [Q,ray,dotProduct,mulVec,Fin.sum_univ_two,slope]
    linear_combination m*ρ^2 * ht
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have ht' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hu := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
    simp [Q,ray,P,D,V,dotProduct,mulVec,Matrix.mul_apply,Fin.sum_univ_two]
    field_simp
    grind

def b (t : ℝ) := π/2-t
def x (y t : ℝ) := y/(m+(M-m)*cos t^2)
def dx (y t : ℝ) := x y t^2*(M-m)*sin (2*t)/y
def K : ℝ := 1/(2*π*√2)
def E (u s : ℝ) := K*exp (-u*H s/2)
def I (j : ℕ) (u a : ℝ) := ∫ s in -a..a, C s^j * E u s
def S (s : ℝ) := sin (2*s-δ)
def edge (u a : ℝ) := S a*E u a - S (-a)*E u (-a)

theorem x_pos {y : ℝ} (hy : 0 < y) (t : ℝ) : 0 < x y t := by
  unfold x m M
  positivity

theorem x_deriv {y : ℝ} (_hy : 0 < y) (t : ℝ) : HasDerivAt (x y) (dx y t) t := by
  have hp : 0 < m+(M-m)*cos t^2 := by unfold m M; positivity
  have he := ((hasDerivAt_const t m).add (((Real.hasDerivAt_cos t).pow 2).const_mul (M-m)))
  convert (hasDerivAt_const t y).fun_div he hp.ne' using 1
  · rfl
  simp only [Pi.add_apply,Pi.pow_apply]
  unfold dx x
  rw [sin_two_mul]
  field_simp
  ring

theorem E_deriv {u v : ℝ → ℝ} {t du dv : ℝ} (hu : HasDerivAt u du t)
    (hv : HasDerivAt v dv t) :
    HasDerivAt (fun a => E (u a) (v a))
      (-E (u t) (v t)*(du*H (v t)/2 - u t*r*S (v t)*dv)) t := by
  have hc := ((hv.const_mul 2).sub_const δ).cos
  have hh := (hc.const_mul r).const_add h
  convert (((hu.neg.mul hh).div_const 2).exp.const_mul K) using 1
  · rfl
  simp only [Pi.mul_apply, Pi.neg_apply]
  unfold E H C S
  ring

theorem eliminate {u : ℝ} (hu : 0 < u) (a : ℝ) :
    I 2 u a = I 0 u a + (2*I 1 u a - edge u a)/(u*r) := by
  have hd (s : ℝ) : HasDerivAt (fun z => S z * E u z)
      (2*(C s^1*E u s) + u*r*(C s^0*E u s - C s^2*E u s)) s := by
    have hsin := (((hasDerivAt_id' s).const_mul 2).sub_const δ).sin
    convert hsin.mul (E_deriv (hasDerivAt_const s u) (hasDerivAt_id' s)) using 1
    · rfl
    unfold S C
    linear_combination -u*r*E u s * sin_sq_add_cos_sq (2*s-δ)
  have hi (j : ℕ) : IntervalIntegrable (fun s => C s^j*E u s) volume (-a) a :=
    (show Continuous (fun s => C s^j*E u s) by unfold E H C; fun_prop).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -a) (b := a)
    (fun s _ => hd s) (((hi 1).const_mul 2).add (((hi 0).sub (hi 2)).const_mul (u*r)))
  rw [intervalIntegral.integral_add ((hi 1).const_mul 2) (((hi 0).sub (hi 2)).const_mul (u*r)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi 0) (hi 2)] at he
  have hr : 0 < r := by rw [amplitude]; norm_num
  simp only [pow_one,pow_zero,one_mul] at he
  unfold I edge
  field_simp
  linarith

def cut (y u s : ℝ) := if u*slope s ≤ y then E u s else 0
def G (y u : ℝ) := ∫ s in -(π/2)..π/2, cut y u s

theorem window {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht' : t < π/2)
    {s : ℝ} (hs : s ∈ Icc (-(π/2)) (π/2)) :
    x y t * slope s ≤ y ↔ |s| ≤ b t := by
  have hp : 0 < m+(M-m)*cos t^2 := by unfold m M; positivity
  have ha := abs_le.mpr hs
  have h₁ : |s| ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [abs_nonneg s,pi_pos],ha⟩
  have h₂ : b t ∈ Icc (-(π/2)) (π/2) := by unfold b; constructor <;> linarith [pi_pos]
  have he := strictMonoOn_sin.le_iff_le h₁ h₂
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht'⟩
  have hs' : 0 ≤ sin |s| := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  have heq : sin |s|^2 = sin s^2 := by rcases le_total 0 s with h|h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h,sin_neg,neg_sq]
  rw [← he,show sin (b t) = cos t from sin_pi_div_two_sub t,
    ← sq_le_sq₀ hs' hc.le,heq,x,div_mul_eq_mul_div,div_le_iff₀ hp,
    mul_le_mul_iff_right₀ hy]
  unfold slope m M
  constructor <;> intro hh <;> linarith

theorem angular_slice {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht' : t < π/2) :
    G y (x y t) = I 0 (x y t) (b t) := by
  have hb : 0 < b t := sub_pos.mpr ht'
  have he : Icc (-(b t)) (b t) ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc (by unfold b; linarith) (by unfold b; linarith)
  unfold G I
  simp only [pow_zero,one_mul]
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, ← inter_eq_left.mpr he,
    ← Measure.restrict_restrict measurableSet_Icc, ← integral_indicator (measurableSet_Icc (a := -b t) (b := b t))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  simp only [cut,window hy ht ht' hs,indicator,mem_Icc,abs_le]

theorem period (y u : ℝ) :
    (∫ s in Ioo (-π) π, cut y u s) = 2*G y u := by
  have hp : Function.Periodic (cut y u) π := by
    intro s
    simp only [cut,slope,sin_add_pi,neg_sq,E,H,C,show 2*(s+π)-δ = (2*s-δ)+2*π by ring,
      cos_add_two_pi]
    rfl
  have hi (a b : ℝ) : IntervalIntegrable (cut y u) volume a b := by
    have hc : Continuous (E u) := by unfold E H C; fun_prop
    have hm : MeasurableSet {s | u*slope s ≤ y} :=
      measurableSet_le (by unfold slope; fun_prop) measurable_const
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp (hc.intervalIntegrable a b)).integrable.indicator hm)
  have h₁ := hp.intervalIntegral_add_eq (-π) (-(π/2))
  have h₂ := hp.intervalIntegral_add_eq 0 (-(π/2))
  rw [neg_add_cancel,show -(π/2)+π = π/2 by ring] at h₁
  rw [zero_add,show -(π/2)+π = π/2 by ring] at h₂
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π),h₁,h₂,two_mul]
  rfl

open HGM.Normal HGM.Examples.CdfLaplace

def kernel (y : ℝ) (p : ℝ × ℝ) := p.1 * cut y (p.1^2) p.2

theorem kernel_int (y a : ℝ) :
    IntegrableOn (kernel y) (Ioc 0 a ×ˢ Ioo (-π) π) := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1 * E (p.1^2) p.2) := by unfold E H C; fun_prop
  have hm : MeasurableSet {p : ℝ × ℝ | p.1^2 * slope p.2 ≤ y} :=
    measurableSet_le (by unfold slope; fun_prop) measurable_const
  have hi := (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (μ := volume) (K := Icc 0 a ×ˢ Icc (-π) π)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  refine (hi.integrable.indicator hm).congr (ae_of_all _ fun p => ?_)
  simp [indicator,kernel,cut,mul_ite]

theorem polar_cdf {u : ℝ} (hu : 0 < u) (y : ℝ) :
    cdf A B u y = ∫ ρ in (0:ℝ)..√u, ρ*(2*G y (ρ^2)) := by
  let W := {z : Vec (Fin 2) | Q A z ≤ u ∧ Q B z ≤ y}
  have hm : MeasurableSet W := (measurableSet_le (Q_continuous A).measurable measurable_const).inter
    (measurableSet_le (Q_continuous B).measurable measurable_const)
  let f := W.indicator (Normal.pdf (ι := Fin 2))
  have hf : Measurable f := (show Continuous (Normal.pdf (ι := Fin 2)) by
    unfold Normal.pdf; fun_prop).measurable.indicator hm
  have hd : LinearMap.det P.toEuclideanLin = 1/√2 := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,jacobian.2]
  have eq : cdf A B u y = ∫ z : Vec (Fin 2), f z := by
    have e := standard_integral (W.indicator (fun _ => (1 : ℝ)))
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at e
    refine e.trans ?_
    apply integral_congr_ae
    filter_upwards with z
    simp [f,indicator,mul_ite]
  have e : cdf A B u y = ∫ z : Vec (Fin 2), (1/√2)*f (P.toEuclideanLin z) := by
    rw [eq, integral_const_mul, ← integral_map
      P.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable hf.aestronglyMeasurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ (hd.trans_ne (by positivity)),
      integral_smul_measure,hd,abs_of_pos (by positivity),ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← (volume_preserving_finTwoArrow ℝ).symm.integral_comp
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding,
    ← integral_comp_polarCoord_symm] at e
  let R := Ioc (0:ℝ) (√u) ×ˢ Ioo (-π) π
  have hr : R ⊆ polarCoord.target := prod_mono Ioc_subset_Ioi_self (Subset.refl _)
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioo
  have hK : (1/√2)*scale (Fintype.card (Fin 2)) = K := by
    simp only [scale,Fintype.card_fin,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*π),K]
    ring
  refine e.trans ?_
  calc
    _ = ∫ p in polarCoord.target, R.indicator (kernel y) p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      let z : Vec (Fin 2) := WithLp.toLp 2 (P *ᵥ ray p.1 p.2)
      change p.1 * ((1/√2)*f z) = _
      obtain ⟨ha,hb,hq⟩ := forms p.1 p.2
      have hz : ‖z‖^2 = p.1^2*H p.2 := (Q_one z).symm.trans hq
      have hw : z ∈ W ↔ p.1^2 ≤ u ∧ p.1^2*slope p.2 ≤ y := by
        change Q A (P *ᵥ ray p.1 p.2) ≤ u ∧ Q B (P *ᵥ ray p.1 p.2) ≤ y ↔ _
        rw [ha,hb]
      have hp' : p ∈ R ↔ p.1^2 ≤ u := by
        simp only [R,mem_prod,mem_Ioc,show 0 < p.1 from hp.1,hp.2,true_and,and_true,Real.le_sqrt hp.1.le hu.le]
      simp only [f,indicator,hw,hp',kernel,cut,E,Normal.pdf,hz,neg_mul]
      split_ifs <;> grind
    _ = ∫ p in R, kernel y p := by
      rw [integral_indicator hR,Measure.restrict_restrict hR,inter_eq_left.mpr hr]
    _ = _ := by
      unfold R
      rw [Measure.volume_eq_prod,setIntegral_prod _ (kernel_int y (√u)),intervalIntegral.integral_of_le (sqrt_nonneg u)]
      apply integral_congr_ae
      filter_upwards with ρ
      simp only [kernel, integral_const_mul,period]

theorem slice_continuous {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht' : t < π/2) :
    ContinuousAt (G y) (x y t) := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := x y t-1) (b := x y t+1) |>.prod
    (isCompact_Icc (a := -(π/2)) (b := π/2))).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => E p.1 p.2) (by unfold E H C; fun_prop)
  refine intervalIntegral.continuousAt_of_dominated_interval (F := cut y)
    (bound := fun _ => max L 0) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards with u
    have hm : MeasurableSet {s | u*slope s ≤ y} :=
      measurableSet_le (by unfold slope; fun_prop) measurable_const
    exact ((show Measurable (E u) by unfold E H C; fun_prop).indicator hm).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show x y t-1 < x y t by linarith)
        (show x y t < x y t+1 by linarith)] with u hu
    filter_upwards with s
    rw [uIoc_of_le (by linarith [pi_pos])]
    intro hs
    unfold cut
    split
    · exact (hL (u,s) ⟨hu,Ioc_subset_Icc_self hs⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  · filter_upwards [volume.ae_ne (b t),volume.ae_ne (-b t)] with s h₁ h₂
    rw [uIoc_of_le (by linarith [pi_pos])]
    intro hs
    have hn : x y t * slope s ≠ y := by
      intro he
      have hp : 0 < m+(M-m)*cos t^2 := by unfold m M; positivity
      rw [x,div_mul_eq_mul_div,div_eq_iff hp.ne',mul_right_inj' hy.ne'] at he
      have hs' := abs_le.mpr (Ioc_subset_Icc_self hs)
      have hsq : sin |s| ^2 = cos t^2 := by
        have hz : sin |s|^2 = sin s^2 := by
          rcases le_total 0 s with h|h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h,sin_neg,neg_sq]
        unfold slope m M at he
        linarith
      have heq : sin |s| = sin (b t) := by
        rw [b,sin_pi_div_two_sub]
        exact (sq_eq_sq₀ (sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]))
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht'⟩).le).mp hsq
      have eq := strictMonoOn_sin.injOn
        (show |s| ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [abs_nonneg s,pi_pos],hs'⟩)
        (show b t ∈ Icc (-(π/2)) (π/2) by unfold b; constructor <;> linarith [pi_pos]) heq
      rcases le_total 0 s with h|h
      · exact h₁ ((abs_of_nonneg h).symm.trans eq)
      · exact h₂ (by rw [abs_of_nonpos h] at eq; linarith)
    unfold cut
    have hmul : ContinuousAt (fun z => z*slope s) (x y t) := by fun_prop
    rcases lt_or_gt_of_ne hn with h|h
    · refine (show ContinuousAt (fun u => E u s) (x y t) by unfold E; fun_prop).congr ?_
      filter_upwards [hmul.eventually (gt_mem_nhds h)] with z hz using (ite_eq_left hz.le).symm
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [hmul.eventually (lt_mem_nhds h)] with z hz using (ite_eq_right hz.not_ge).symm

theorem F_x {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht' : t < π/2) :
    HasDerivAt (fun u => cdf A B u y) (I 0 (x y t) (b t)) (x y t) := by
  let u := x y t
  have hu : 0 < u := x_pos hy t
  have hr := sqrt_pos.mpr hu
  let g := fun ρ : ℝ => ρ*(2*G y (ρ^2))
  have hi (a : ℝ) : IntegrableOn g (Ioc 0 a) := by
    have h := kernel_int y a
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h
    simpa only [kernel, integral_const_mul,period,IntegrableOn,g] using! h.integral_prod_left
  have hc : ContinuousAt g (√u) := by
    have hh : ContinuousAt (G y) ((√u)^2) := by
      rw [sq_sqrt hu.le]; exact slice_continuous hy ht ht'
    exact continuousAt_id.mul (continuousAt_const.mul (hh.comp (f := fun z : ℝ => z^2) (by fun_prop)))
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le |>.mpr (hi _))
    ⟨Ioc 0 (√u+1),Ioc_mem_nhds hr (by linarith),(hi _).aestronglyMeasurable⟩ hc
  have e := hd.comp u ((hasDerivAt_id' u).sqrt hu.ne')
  have he : g (√u) * (1 / (2*√u)) = I 0 (x y t) (b t) := by
    unfold g
    rw [sq_sqrt hu.le,show G y u = _ from angular_slice hy ht ht']
    field_simp
  rw [he] at e
  exact e.congr_of_eventuallyEq ((lt_mem_nhds hu).mono fun z hz => polar_cdf hz y)

private theorem rescale (f : ℝ → ℝ) (a : ℝ) :
    (∫ z in (-1:ℝ)..1, a*f (a*z)) = ∫ z in -a..a, f z := by
  rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left,mul_neg_one,mul_one]

private theorem diff_fixed (W L : ℝ → ℝ → ℝ)
    (hcW : ∀ a, Continuous (W a)) (hcL : Continuous (Function.uncurry L))
    (hdiff : ∀ a z, HasDerivAt (fun q => W q z) (L a z) a) (t : ℝ) :
    HasDerivAt (fun a => ∫ z in (-1:ℝ)..1, W a z) (∫ z in (-1:ℝ)..1, L t z) t := by
  have hl : Continuous (L t) := hcL.comp
    (show Continuous (fun z : ℝ => (t,z)) by fun_prop)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod
    (isCompact_uIcc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn hcL.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := W) (F' := L) (bound := fun _ => D) (μ := volume) (a := -1) (b := 1)
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall fun a => (hcW a).aestronglyMeasurable)
    ((hcW t).intervalIntegrable _ _) hl.aestronglyMeasurable
    (ae_of_all _ fun z hz a ha => hD (a,z) ⟨ha,uIoc_subset_uIcc hz⟩) intervalIntegrable_const
    (ae_of_all _ fun z _ a _ => hdiff a z)).2

private theorem moving (f g j : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hj : Continuous (Function.uncurry j))
    (hd : ∀ {u v : ℝ → ℝ} {t du dv : ℝ}, HasDerivAt u du t → HasDerivAt v dv t →
      HasDerivAt (fun a => f (u a) (v a)) (du*g (u t) (v t) + dv*j (u t) (v t)) t)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (fun a => ∫ z in -b a..b a, f (x y a) z)
      (dx y t*(∫ z in -b t..b t, g (x y t) z) - f (x y t) (b t) - f (x y t) (-b t)) t := by
  let W := fun a z => b a * f (x y a) (b a*z)
  let J := fun a z => f (x y a) (b a*z) + z*b a*j (x y a) (b a*z)
  let L := fun a z => dx y a*(b a*g (x y a) (b a*z)) - J a z
  have hb (a) : HasDerivAt b (-1) a := (hasDerivAt_id' a).const_sub (π/2)
  have hx : Continuous (x y) := continuous_iff_continuousAt.mpr fun a => (x_deriv hy a).continuousAt
  have hc : Continuous b := by unfold b; fun_prop
  have hdx : Continuous (dx y) := ((hx.pow 2 |>.mul continuous_const).mul
    (show Continuous (fun z : ℝ => sin (2*z)) by fun_prop)).div_const y
  have hcW (a) : Continuous (W a) := continuous_const.mul (hf.comp
    (show Continuous (fun z => (x y a,b a*z)) by fun_prop))
  have hcL : Continuous (Function.uncurry L) := by
    have hp : Continuous (fun p : ℝ × ℝ => (x y p.1,b p.1*p.2)) :=
      (hx.comp continuous_fst).prodMk ((hc.comp continuous_fst).mul continuous_snd)
    exact (hdx.comp continuous_fst |>.mul ((hc.comp continuous_fst).mul (hg.comp hp))).sub
      ((hf.comp hp).add ((continuous_snd.mul (hc.comp continuous_fst)).mul (hj.comp hp)))
  have hdiff (a z) : HasDerivAt (fun q => W q z) (L a z) a := by
    convert (hb a).mul (hd (x_deriv hy a) ((hb a).mul_const z)) using 1
    unfold L J
    ring
  have h := diff_fixed W L hcW hcL hdiff t
  have hp : Continuous (fun z : ℝ => (x y t,b t*z)) := by fun_prop
  have hi : Continuous (J t) := (hf.comp hp).add
    ((continuous_id'.mul continuous_const).mul (hj.comp hp))
  have he (z : ℝ) : HasDerivAt (fun z => z*f (x y t) (b t*z)) (J t z) z := by
    convert (hasDerivAt_id' z).mul (hd (hasDerivAt_const z (x y t))
      ((hasDerivAt_id' z).const_mul (b t))) using 1
    unfold J
    ring
  have hJ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => he z)
    (hi.intervalIntegrable (-1) 1)
  have hg' : Continuous (fun z => dx y t*(b t*g (x y t) (b t*z))) :=
    continuous_const.mul (continuous_const.mul (hg.comp hp))
  unfold W L at h
  rw [intervalIntegral.integral_sub (hg'.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,rescale,hJ] at h
  simp_rw [rescale] at h
  simp only [mul_one,mul_neg_one,one_mul,neg_one_mul] at h
  rw [sub_sub]
  simpa only [sub_neg_eq_add] using h

theorem moment_deriv (j : ℕ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (fun a => I j (x y a) (b a))
      (-dx y t*(h*I j (x y t) (b t)+r*I (j+1) (x y t) (b t))/2 -
        C (b t)^j*E (x y t) (b t) - C (-b t)^j*E (x y t) (-b t)) t := by
  let f := fun u s => C s^j*E u s
  let g := fun u s => -(h*f u s+r*(C s^(j+1)*E u s))/2
  let J := fun u s => (-(j:ℝ)*C s^(j-1)*2*S s)*E u s + f u s*u*r*S s
  have hf : Continuous (Function.uncurry f) := by unfold Function.uncurry f E H C; fun_prop
  have hg : Continuous (Function.uncurry g) := by unfold Function.uncurry g f E H C; fun_prop
  have hj : Continuous (Function.uncurry J) := by unfold Function.uncurry J f E H C S; fun_prop
  have hd {u v : ℝ → ℝ} {a du dv : ℝ} (hu : HasDerivAt u du a) (hv : HasDerivAt v dv a) :
      HasDerivAt (fun z => f (u z) (v z)) (du*g (u a) (v a)+dv*J (u a) (v a)) a := by
    have hc := (((hv.const_mul 2).sub_const δ).cos.pow j)
    convert hc.mul (E_deriv hu hv) using 1
    · rfl
    simp only [g,J,f,H,C,S,Pi.pow_apply,pow_succ]
    ring
  have he := moving f g J hf hg hj hd hy t
  have hi (k : ℕ) : IntervalIntegrable (fun s => C s^k*E (x y t) s) volume (-b t) (b t) :=
    (show Continuous (fun s => C s^k*E (x y t) s) by unfold E H C; fun_prop).intervalIntegrable _ _
  unfold g f at he
  rw [intervalIntegral.integral_div,intervalIntegral.integral_neg,
    intervalIntegral.integral_add ((hi j).const_mul h) ((hi (j+1)).const_mul r),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  unfold I
  convert he using 1
  ring

def second (u a : ℝ) := I 0 u a + (2*I 1 u a - edge u a)/(u*r)

/-- The five components in the order used by rotated_sweep. -/
theorem fixed_y {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht' : t < π/2) :
    let u := x y t
    let d := dx y t
    let a := b t
    let ep := E u a
    let em := E u (-a)
    HasDerivAt (fun z => cdf A B (x y z) y) (d*I 0 u a) t ∧
    HasDerivAt (fun z => I 0 (x y z) (b z))
      (-d*(h*I 0 u a+r*I 1 u a)/2-ep-em) t ∧
    HasDerivAt (fun z => I 1 (x y z) (b z))
      (-d*(h*I 1 u a+r*second u a)/2-C a*ep-C (-a)*em) t ∧
    HasDerivAt (fun z => E (x y z) (b z)) (-ep*(d*H a/2+u*r*S a)) t ∧
    HasDerivAt (fun z => E (x y z) (-b z)) (-em*(d*H (-a)/2-u*r*S (-a))) t := by
  dsimp only
  have hb : HasDerivAt b (-1) t := (hasDerivAt_id' t).const_sub (π/2)
  have hx := x_deriv hy t
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,mul_comm] using (F_x hy ht ht').comp t hx
  · simpa only [pow_zero,one_mul] using moment_deriv 0 hy t
  · unfold second
    rw [← eliminate (x_pos hy t)]
    simpa only [pow_one] using moment_deriv 1 hy t
  · simpa only [mul_neg_one,sub_neg_eq_add] using E_deriv hx hb
  · simpa only [neg_neg,mul_one,Pi.neg_apply] using E_deriv hx hb.neg

end HGM.Examples.RotatedPair
