module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic.LinearCombination
public import HGM.Probability
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace HGM.T5.Laplace

variable {k : ℕ}
abbrev V (k : ℕ) := Fin k → ℝ

def pdf (a : ℝ) := (Ioi (0 : ℝ)).indicator fun x =>
  ((1/2 : ℝ)^a / Gamma a) * (x^(a-1) * exp (-(x/2)))

theorem gammaTilt {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    (∫ x, pdf a x * exp (-(u*x))) = (1+2*u)^(-a) := by
  have hp : 0 < 1/2 + u := by linarith
  unfold pdf
  have hi (x : ℝ) : pdf a x * exp (-(u*x)) =
      (Ioi (0:ℝ)).indicator (fun y => ((1/2 : ℝ)^a / Gamma a) *
        (y^(a-1) * exp (-(y/2))) * exp (-(u*y))) x := by
    simp only [pdf, indicator_mul_left]
  unfold pdf at hi
  simp_rw [hi]
  rw [integral_indicator measurableSet_Ioi]
  have e (x : ℝ) : ((1/2 : ℝ)^a / Gamma a) * (x^(a-1) * exp (-(x/2))) * exp (-(u*x)) =
      ((1/2 : ℝ)^a / Gamma a) * (x^(a-1) * exp (-((1/2+u)*x))) := by
    rw [mul_assoc, mul_assoc, ← exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha hp,
    rpow_neg (by positivity), ← inv_rpow (by positivity)]
  have h := (Gamma_pos_of_pos ha).ne'
  rw [show (1+2*u)⁻¹ = 1/2 * (1/(1/2+u)) by field_simp,
    mul_rpow (by norm_num) (by positivity)]
  field_simp


theorem weight {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x * pdf a x = 2*a * pdf (a+1) x := by
  by_cases hx : 0 < x
  · simp only [pdf, indicator_of_mem (mem_Ioi.mpr hx), Gamma_add_one ha.ne',
      rpow_add (by norm_num : (0:ℝ) < 1/2), rpow_one, add_sub_cancel_right,
      rpow_sub_one hx.ne']
    have h := (Gamma_pos_of_pos ha).ne'
    field_simp

  · simp [pdf, hx]

def B (l : V k) (s t : ℝ) (i : Fin k) := 1+2*(s+l i*t)
def F (a l : V k) (s t : ℝ) := ∏ i, B l s t i ^ (-a i)
def M (a l : V k) (i : Fin k) (s t : ℝ) := 2*a i * F a l s t / B l s t i
def X (x : V k) := ∑ j, x j
def Y (l x : V k) := ∑ j, l j * x j
def law (a x : V k) := ∏ j, pdf (a j) (x j)
def K (s t x y : ℝ) := exp (-(s*x+t*y))
def transform (g l : V k) (s t : ℝ) (w : V k → ℝ) :=
  ∫ x, w x * law g x * K s t (X x) (Y l x)

variable {a l : V k} {s t : ℝ}
theorem transformF (ha : ∀ i, 0 < a i) (hl : ∀ i, 0 ≤ l i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transform a l s t (fun _ => 1) = F a l s t := by
  have e (x : V k) : K s t (X x) (Y l x) = ∏ i, exp (-((s+l i*t)*x i)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    unfold K X Y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold transform law
  simp_rw [one_mul, e, ← Finset.prod_mul_distrib]
  refine (integral_fintype_prod_eq_prod (μ := fun _ => volume) (fun i x => pdf (a i) x * exp (-((s+l i*t)*x)))).trans ?_
  exact Finset.prod_congr rfl fun i _ => gammaTilt (ha i) (by have := hl i; positivity)

theorem transformM (ha : ∀ i, 0 < a i) (hl : ∀ i, 0 ≤ l i) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (i : Fin k) : transform a l s t (fun x => x i) = M a l i s t := by
  let c : V k := fun j => a j + if j = i then 1 else 0
  have hc (j) : 0 < c j := by unfold c; split <;> linarith [ha j]
  have e (x : V k) : x i * law a x = 2*a i * law c x := by
    unfold law
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => pdf (c j) (x j)) (Finset.mem_univ i),
      ← mul_assoc, weight (ha i), mul_assoc (2*a i)]
    simp only [c, ite_true]
    apply congrArg (fun z => 2*a i * (pdf (a i+1) (x i) * z))
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  have eq : transform a l s t (fun x => x i) = 2*a i * transform c l s t (fun _ => 1) := by
    unfold transform
    simp_rw [one_mul, e, mul_assoc, integral_const_mul]
  rw [eq, transformF hc hl hs ht]
  unfold M F
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => B l s t j ^ (-a j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, B l s t j ^ (-c j)) =
      ∏ j ∈ Finset.univ.erase i, B l s t j ^ (-a j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [c, (Finset.mem_erase.mp hj).1]
  have hb : 0 < B l s t i := by unfold B; have := hl i; positivity
  rw [he, show -c i = -a i - 1 by simp [c]; ring, rpow_sub_one hb.ne']
  ring

private theorem logProd (f : Fin k → ℝ → ℝ) (d : V k) (x : ℝ)
    (h : ∀ j, HasDerivAt (f j) (d j * f j x) x) (S : Finset (Fin k)) :
    HasDerivAt (fun r => ∏ j ∈ S, f j r) ((∑ j ∈ S, d j) * ∏ j ∈ S, f j x) x := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1:ℝ)
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert (h i).mul ih using 1
    ring

private theorem partials (a c : V k) (b : ℝ → V k) (x : ℝ)
    (hp : ∀ j, 0 < b x j) (hd : ∀ j, HasDerivAt (fun r => b r j) (2*c j) x)
    (i : Fin k) :
    let f := fun r => ∏ j, b r j ^ (-a j)
    let m := fun j r => 2*a j * f r / b r j
    deriv f x = -(∑ j, c j * m j x) ∧
      b x i * deriv (m i) x = 2*a i * deriv f x - 2*c i * m i x := by
  intro f m
  let d := fun j => -(2*c j*a j/b x j)
  have hf := logProd (fun j r => b r j ^ (-a j)) d x (fun j => by
    convert (hd j).rpow_const (p := -a j) (Or.inl (hp j).ne') using 1
    rw [rpow_sub_one (hp j).ne']
    unfold d
    ring) Finset.univ
  constructor
  · rw [show deriv f x = _ from hf.deriv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold d m f
    ring
  · have hm := (hf.const_mul (2*a i)).div (hd i) (hp i).ne'
    rw [show deriv (m i) x = _ from hm.deriv, show deriv f x = _ from hf.deriv]
    unfold m f
    have := (hp i).ne'
    field_simp


def residuals (a l : V k) (s t : ℝ) : Prop :=
  let f := F a l s t
  let m := fun i => M a l i s t
  let A := ∑ j, a j;
  -deriv (fun r => F a l r t) s - (∑ j, m j) = 0 ∧
  -deriv (fun r => F a l s r) t - (∑ j, l j*m j) = 0 ∧
  ∀ i,
       let ds := deriv (fun r => M a l i r t) s
       let dt := deriv (M a l i s) t;
       (s+l i*t)*m i - (a i*f - m i/2) = 0 ∧
       -(2*m i+s*ds+t*dt) - ((A-1)*m i + ds/2) = 0 ∧
       -l i*t*ds + (m i+t*dt) - (a i*(∑ j, m j) - (A-1)*m i) = 0

theorem checkAll (a : V k) (hl : ∀ i, 0 ≤ l i) (hs : 0 < s) (ht : 0 < t) :
    residuals a l s t := by
  have hp (i) : 0 < B l s t i := by unfold B; have := hl i; positivity
  have bx (j) : HasDerivAt (fun r => B l r t j) (2*1) s := by
    unfold B
    convert (((hasDerivAt_id' s).add_const (l j*t)).const_mul 2).const_add 1 using 1
  have by' (j) : HasDerivAt (fun r => B l s r j) (2*l j) t := by
    unfold B
    simpa using ((((hasDerivAt_id' t).const_mul (l j)).const_add s).const_mul 2).const_add 1
  let m := fun i => M a l i s t
  have hx (i) := partials a (fun _ => 1) (fun r => B l r t) s hp bx i
  have hy (i) := partials a l (B l s) t hp by' i
  have fx : deriv (fun r => F a l r t) s = -(∑ j, m j) := by
    cases isEmpty_or_nonempty (Fin k) with
    | inl h => simp [F]
    | inr h => simpa only [one_mul] using! (hx h.some).1
  have fy : deriv (fun r => F a l s r) t = -(∑ j, l j*m j) := by
    cases isEmpty_or_nonempty (Fin k) with
    | inl h => simp [F]
    | inr h => exact (hy h.some).1
  refine ⟨by rw [fx]; ring, by rw [fy]; ring, ?_⟩
  intro i ds dt
  have h3 (j) : B l s t j * m j = 2*a j*F a l s t :=
    mul_div_cancel₀ _ (hp j).ne'
  have sum : (1+2*s)*(∑ j, m j) + 2*t*(∑ j, l j*m j) =
      2*(∑ j, a j)*F a l s t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← h3 j]; unfold B; ring
  have dx : B l s t i * ds = 2*a i * deriv (fun r => F a l r t) s - 2*1*m i := (hx i).2
  have dy : B l s t i * dt = 2*a i * deriv (fun r => F a l s r) t - 2*l i*m i := (hy i).2
  rw [fx] at dx
  rw [fy] at dy
  have e := h3 i
  have nz := (hp i).ne'
  unfold B at e dx dy nz
  change (s+l i*t)*m i - _ = 0 ∧ _
  refine ⟨by linear_combination e/2, ?_, ?_⟩
  · apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination -(s+1/2)*dx - t*dy + a i*sum - (∑ j, a j)*e
  · apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination -l i*t*dx + t*dy - a i*sum + (∑ j, a j)*e

theorem example4 (hs : 0 < s) (ht : 0 < t) :
    residuals ![1,1] ![1,3] s t :=
  checkAll _ (by intro i; fin_cases i <;> norm_num) hs ht

theorem example3 (hs : 0 < s) (ht : 0 < t) :
    residuals ![1/2,1/2,1/2] ![1,2,3] s t :=
  checkAll _ (by intro i; fin_cases i <;> norm_num) hs ht

theorem example7 (hs : 0 < s) (ht : 0 < t) :
    residuals ![1/2,1,1/2,3/2] ![1,3,4,7] s t :=
  checkAll _ (by intro i; fin_cases i <;> norm_num) hs ht

/-- Either coordinate can be placed first. The bound is uniform for |r-s| < s/2. -/
theorem coordinate {w u v : V k → ℝ} (hw : Integrable w) (hu : Measurable u)
    (hv : Measurable v) (h : ∀ x, w x ≠ 0 → 0 ≤ u x ∧ 0 ≤ v x)
    (hs : 0 < s) (ht : 0 ≤ t) :
    Integrable (fun x => w x * K s t (u x) (v x) * (-u x)) ∧
    HasDerivAt (fun r => ∫ x, w x * K r t (u x) (v x))
      (∫ x, w x * K s t (u x) (v x) * (-u x)) s := by
  have meas (r : ℝ) : AEStronglyMeasurable (fun x => w x * K r t (u x) (v x)) volume :=
    hw.aestronglyMeasurable.mul (show Measurable (fun x => K r t (u x) (v x)) by
      unfold K; fun_prop).aestronglyMeasurable
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => w x * K r t (u x) (v x))
    (F' := fun r x => w x * K r t (u x) (v x) * (-u x))
    (Metric.ball_mem_nhds s (half_pos hs)) (Eventually.of_forall meas) ?_
    ((meas s).mul hu.neg.aestronglyMeasurable) ?_ (hw.norm.mul_const (2/s)) ?_
  · refine hw.norm.mono' (meas s) (ae_of_all _ fun x => ?_)
    by_cases hx : w x = 0
    · simp [hx]
    obtain ⟨h₁,h₂⟩ := h x hx
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg (w x)) ?_
    rw [K, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  · refine ae_of_all _ fun x r hr => ?_
    by_cases hx : w x = 0
    · simp [hx]
    obtain ⟨h₁,h₂⟩ := h x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    simp only [norm_mul, norm_neg, K, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg h₁, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [exp_neg, inv_mul_eq_div, div_le_div_iff₀ (exp_pos _) hs]
    nlinarith [add_one_le_exp (r*u x+t*v x), mul_le_mul_of_nonneg_right
      (show s/2 ≤ r by linarith) h₁, mul_nonneg ht h₂]
  · refine ae_of_all _ fun x r _ => ?_
    unfold K
    convert! (((((hasDerivAt_id' r).mul_const (u x)).add_const (t*v x)).neg).exp.const_mul
      (w x)) using 1
    simp only [Pi.neg_apply]; ring

abbrev P := ℝ × ℝ
def plane (l x : V k) : P := (X x, Y l x)
def W (a : V k) (i : Option (Fin k)) (x : V k) :=
  (match i with | none => 1 | some j => x j) * law a x

theorem supportW (a : V k) (hl : ∀ i, 0 ≤ l i) (i : Option (Fin k))
    (x : V k) (hx : W a i x ≠ 0) : 0 ≤ X x ∧ 0 ≤ Y l x := by
  have hn (j) : 0 ≤ x j := by
    by_contra! h
    have he : law a x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pdf, not_lt.mpr h.le])
    exact hx (by simp [W, he])
  exact ⟨Finset.sum_nonneg fun j _ => hn j, Finset.sum_nonneg fun j _ => mul_nonneg (hl j) (hn j)⟩

theorem finiteW (ha : ∀ i, 0 < a i) (i : Option (Fin k)) : Integrable (W a i) := by
  by_contra h
  have hz := integral_undef h
  let z : V k := fun _ => 0
  have hl : ∀ j, 0 ≤ z j := fun _ => le_rfl
  cases i with
  | none =>
    have hh := transformF ha hl le_rfl le_rfl
    simp [transform, F, K, B] at hh
    simp [W, hh] at hz
  | some j =>
    have hh := transformM ha hl le_rfl le_rfl j
    simp [transform, M, F, K, B] at hh
    simp [W, hh, (ha j).ne'] at hz

theorem coordinateX (ha : ∀ i, 0 < a i) (hl : ∀ i, 0 ≤ l i) (hs : 0 < s) (ht : 0 < t)
    (i : Option (Fin k)) :
    Integrable (fun x => W a i x * K s t (X x) (Y l x) * (-X x)) ∧
    HasDerivAt (fun r => ∫ x, W a i x * K r t (X x) (Y l x))
      (∫ x, W a i x * K s t (X x) (Y l x) * (-X x)) s :=
  coordinate (finiteW ha i) (u := X) (v := Y l) (by unfold X; fun_prop)
    (by unfold Y; fun_prop) (supportW a hl i) hs ht.le

theorem coordinateY (ha : ∀ i, 0 < a i) (hl : ∀ i, 0 ≤ l i) (hs : 0 < s) (ht : 0 < t)
    (i : Option (Fin k)) :
    HasDerivAt (fun r => ∫ x, W a i x * K s r (X x) (Y l x))
      (∫ x, W a i x * K s t (X x) (Y l x) * (-Y l x)) t := by
  simpa only [K, add_comm] using (coordinate (finiteW ha i) (u := Y l) (v := X)
    (by unfold Y; fun_prop) (by unfold X; fun_prop)
    (fun x hx => (supportW a hl i x hx).symm) ht hs.le).2

open scoped ContDiff
def scale (n : ℕ) : ℝ := 1/(n+1:ℝ)
def bump : ContDiffBump (0 : P) := ⟨1,2,by norm_num,by norm_num⟩
def test (s t : ℝ) (n : ℕ) (p : P) := K s t p.1 p.2 * bump (scale n • p)

theorem isTest (s t : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (test s t n) ∧ HasCompactSupport (test s t n) := by
  refine ⟨?_, (bump.hasCompactSupport.comp_smul (show scale n ≠ 0 by unfold scale; positivity)).mul_left⟩
  exact (show ContDiff ℝ ∞ (fun p : P => K s t p.1 p.2) from
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).neg.exp).mul
    (bump.contDiff.comp (contDiff_const.fun_smul contDiff_id))

def db (v p : P) := fderiv ℝ (⇑bump) p v

private theorem calcTest (s t : ℝ) (n : ℕ) (v p : P) :
    -(fderiv ℝ (test s t n) p v) = K s t p.1 p.2 *
      ((s*v.1+t*v.2)*bump (scale n • p) - scale n * db v (scale n • p)) := by
  let L := s • ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h := ((L.hasFDerivAt (x := p)).neg.exp).mul
    (((bump.contDiff (n := 1)).differentiable (by norm_num) (scale n • p)).hasFDerivAt.comp p
      ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul (scale n)))
  change -fderiv ℝ (fun q => exp (-(L q)) * bump (scale n • q)) p v = _
  erw [h.fderiv]
  simp [L, K, db]
  ring

/-- Whole-plane weak derivative, tested against smooth compact cutoffs of the kernel.
The two coordinate directions give the multipliers s and t. -/
theorem weakTransform (ha : ∀ i, 0 < a i) (hl : ∀ i, 0 ≤ l i)
    (hs : 0 < s) (ht : 0 < t) (i : Option (Fin k)) (v : P) :
    Tendsto (fun n => ∫ x, W a i x * (-(fderiv ℝ (test s t n) (plane l x) v)))
      atTop (𝓝 ((s*v.1+t*v.2) * ∫ x, W a i x * K s t (X x) (Y l x))) := by
  let c := s*v.1+t*v.2
  let g := fun x => W a i x * K s t (X x) (Y l x)
  have hw := finiteW ha i
  have hc : Continuous (plane l) := by unfold plane X Y; fun_prop
  have hg : Integrable g := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul
      (show Continuous (fun x => K s t (X x) (Y l x)) by unfold K X Y; fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    by_cases hx : W a i x = 0
    · simp [g, hx]
    obtain ⟨h₁,h₂⟩ := supportW a hl i x hx
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg (W a i x))
    rw [K, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hd : Continuous (db v) :=
    ((bump.contDiff (n := 1)).continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (bump.hasCompactSupport.fderiv_apply ℝ v).exists_bound_of_continuous hd
  let q := fun n p => c*bump (scale n • p) - scale n * db v (scale n • p)
  have hq (n) : Continuous (fun x => q n (plane l x)) := by
    have hp := hc.const_smul (scale n)
    exact (continuous_const.mul (bump.continuous.comp hp)).sub
      (continuous_const.mul (hd.comp hp))
  have he (n) (x : V k) : W a i x * (-(fderiv ℝ (test s t n) (plane l x) v)) =
      g x * q n (plane l x) := by
    rw [calcTest, ← mul_assoc]; rfl
  simp_rw [he]
  rw [mul_comm, ← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * (‖c‖+C))
    (fun n => hg.aestronglyMeasurable.mul (hq n).aestronglyMeasurable)
    (hg.norm.mul_const _) ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg bump.nonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) bump.le_one
    · rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ scale n by unfold scale; positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (show scale n ≤ 1 from
        div_le_one_of_le₀ (by simp) (by positivity))).trans (hC _)
  · refine ae_of_all _ fun x => ?_
    have hz : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hp : Tendsto (fun n => scale n • plane l x) atTop (𝓝 0) := by
      simpa using hz.smul_const (plane l x)
    have hb : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
    have hq' : Tendsto (fun n => q n (plane l x)) atTop (𝓝 c) := by
      simpa only [hb, mul_one, zero_mul, sub_zero] using!
        ((bump.continuous.continuousAt.tendsto.comp hp).const_mul c).sub
          (hz.mul (hd.continuousAt.tendsto.comp hp))
    exact hq'.const_mul (g x)

end HGM.T5.Laplace
