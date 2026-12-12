module

public import HGM.T5.LaplaceModel
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace HGM.Reference.GammaMixture
open T5
variable {k : ℕ} (p : Spectrum k)

def m := p.lam ⟨0, by have := p.two_le; omega⟩
def q (i : Fin k) := 1 - m p / p.lam i
def A := ∑ i, Normal.shape p i

theorem minimum : 0 < m p ∧ IsLeast (range p.lam) (m p) := by
  refine ⟨p.pos _, ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact p.ordered.monotone (Fin.le_def.mpr (Nat.zero_le _))

theorem bounds (i : Fin k) : 0 ≤ q p i ∧ q p i < 1 := by
  have h := minimum p
  exact ⟨sub_nonneg.mpr ((div_le_one (p.pos i)).mpr (h.2.2 (mem_range_self i))),
    sub_lt_self _ (div_pos h.1 (p.pos i))⟩

theorem A_pos : 0 < A p :=
  Finset.sum_pos (fun i _ => Normal.shape_pos p i)
    ⟨⟨0, by have := p.two_le; omega⟩, Finset.mem_univ _⟩

/-- Index n stores the coefficient of degree n in the logarithmic derivative. -/
def coeff (n : ℕ) := ∑ i, Normal.shape p i * q p i ^ (n+1)

def w : ℕ → ℝ
  | 0 => exp (∑ i, Normal.shape p i * log (1 - q p i))
  | n+1 => (∑ j ∈ Finset.range (n+1), coeff p j * w (n-j)) / (n+1 : ℝ)
termination_by n => n
decreasing_by omega

theorem initial : w p 0 = exp (∑ i, Normal.shape p i * log (1 - q p i)) := by rw [w]

theorem recurrence (n : ℕ) : w p (n+1) =
    (∑ j ∈ Finset.range (n+1), coeff p j * w p (n-j)) / (n+1 : ℝ) := by rw [w]

private theorem coeff_nn (n : ℕ) : 0 ≤ coeff p n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Normal.shape_pos p i).le
    (pow_nonneg (bounds p i).1 _)

theorem nonneg (n : ℕ) : 0 ≤ w p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [initial]; exact (exp_pos _).le
    | succ n =>
      rw [recurrence]
      exact div_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (coeff_nn p j) (ih (n-j) (by omega))) (by positivity)

private def D (x : ℝ) := ∑ i, Normal.shape p i * q p i / (1 - q p i * x)

private theorem coeff_sum {x : ℝ} (hx : ∀ i, q p i * |x| < 1) :
    HasSum (fun n => coeff p n * x^n) (D p x) := by
  simp only [coeff, Finset.sum_mul, D]
  apply hasSum_sum (f := fun i n => Normal.shape p i * q p i ^ (n+1) * x^n)
  intro i _
  have h : ‖q p i * x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bounds p i).1]
    exact hx i
  simpa only [mul_pow, pow_succ', mul_assoc, div_eq_mul_inv] using
    (hasSum_geometric_of_norm_lt_one h).mul_left (Normal.shape p i * q p i)

/-- A common majorant on a disk larger than the unit disk. -/
private theorem bound {r : ℝ} (hr : 1 < r) (hq : ∀ i, q p i * r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, w p n * r ^ n ≤ C := by
  have hr0 : 0 < r := by linarith
  have hs := coeff_sum p (x := r) (by rwa [abs_of_pos hr0])
  obtain ⟨N,hN⟩ := exists_nat_gt (D p r * r)
  let C := ∑ j ∈ Finset.range (N+1), w p j * r^j
  have hp (j : ℕ) : 0 ≤ w p j * r^j := mul_nonneg (nonneg p j) (by positivity)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hp i
  refine ⟨C, hC, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · exact Finset.single_le_sum (f := fun j => w p j * r^j) (fun j _ => hp j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    obtain _ | n := n
    · omega
    rw [recurrence, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < n + 1),
      Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), coeff p j * r^j * (C * r) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have e : r^(n+1) = r^j * r^(n-j) * r := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hj'), pow_succ]
        rw [e, show coeff p j * w p (n-j) * (r^j * r^(n-j) * r) =
          coeff p j * r^j * (w p (n-j) * r^(n-j) * r) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ih _ (by omega)) hr0.le)
          (mul_nonneg (coeff_nn p _) (by positivity))
      _ ≤ D p r * (C * r) := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum _ fun j _ => mul_nonneg (coeff_nn p j) (by positivity)
      _ ≤ C * (n + 1 : ℝ) := by
        rw [show D p r * (C * r) = C * (D p r * r) by ring]
        exact mul_le_mul_of_nonneg_left (hN.le.trans (by exact_mod_cast le_of_not_ge hn)) hC

private def W (x : ℝ) := ∑' n, w p n * x^n
private def dw (n : ℕ) (x : ℝ) := w p n * (n * x^(n-1))

private theorem series {r x : ℝ} (hr : 1 < r) (hq : ∀ i, q p i * r < 1) (hx : |x| < r) :
    Summable (fun n => w p n * x^n) := by
  obtain ⟨C,_,hC⟩ := bound p hr hq
  have hr0 : 0 < r := by linarith
  have hs := (hasSum_geometric_of_lt_one (div_nonneg (abs_nonneg x) hr0.le)
    ((div_lt_one hr0).mpr hx)).summable.mul_left C
  refine .of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonneg p n), abs_pow, div_pow,
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC n) (by positivity)

private theorem dseries {r x : ℝ} (hr : 1 < r) (hq : ∀ i, q p i * r < 1) (hx : |x| < r) :
    HasSum (fun n => dw p n x) (D p x * W p x) := by
  have hc := coeff_sum p (x := x) fun i =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (bounds p i).1) (hq i)
  have ht := hasSum_sum_range_mul_of_summable_norm hc.summable.norm (series p hr hq hx).norm
  rw [hc.tsum_eq] at ht
  have he (n : ℕ) : dw p (n+1) x = ∑ j ∈ Finset.range (n+1),
      coeff p j * x^j * (w p (n-j) * x^(n-j)) := by
    simp only [dw, recurrence, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e : x^j * x^(n-j) = x^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [← e]; ring
  have h : HasSum (fun n => dw p (n+1) x) (D p x * W p x) := by
    simp_rw [he]; exact ht
  simpa [dw] using (hasSum_nat_add_iff (f := fun n => dw p n x) 1).mp h

private theorem dW {r s x : ℝ} (hr : 1 < r) (hq : ∀ i, q p i * r < 1)
    (hs : s < r) (hx : x ∈ Ioo (-s) s) : HasDerivAt (W p) (D p x * W p x) x := by
  have h0 : 0 < s := by linarith [hx.1,hx.2]
  have hu := (dseries p hr hq (x := s) (by rwa [abs_of_pos h0])).summable
  rw [← (dseries p hr hq ((abs_lt.mpr hx).trans hs)).tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => w p n * y^n) (g' := dw p)
    hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ hx (series p hr hq ((abs_lt.mpr hx).trans hs)) hx
  · intro n y _
    simpa [dw] using (((hasDerivAt_id' y).pow n).const_mul (w p n))
  · intro n y hy
    simp only [dw, Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonneg p n),
      Nat.abs_cast, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le _) (by positivity)) (nonneg p n)

private def G (x : ℝ) := ∏ i, (1 - q p i * x) ^ (-Normal.shape p i)

private theorem dG {x : ℝ} (hx : ∀ i, q p i * x < 1) :
    HasDerivAt (G p) (D p x * G p x) x := by
  unfold G D
  generalize (Finset.univ : Finset (Fin k)) = S
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert i S hi ih =>
    have h := (sub_pos.mpr (hx i)).ne'
    have hd : HasDerivAt (fun y => (1 - q p i * y)^(-Normal.shape p i))
        (Normal.shape p i * q p i / (1 - q p i * x) *
          (1 - q p i * x)^(-Normal.shape p i)) x := by
      convert (((hasDerivAt_id' x).const_mul (q p i)).const_sub 1).rpow_const
        (p := -Normal.shape p i) (Or.inl h) using 1
      rw [rpow_sub_one h]; ring
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert hd.mul ih using 1
    ring

theorem generating {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n => w p n * x^n)
      (∏ i, ((1 - q p i) / (1 - q p i * x)) ^ Normal.shape p i) := by
  have he : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i, q p i * r < 1 := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using (bounds p i).2 : q p i * id 1 < 1))
  obtain ⟨r,hq,hr⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (1 : ℝ), r ∈ Ioi 1)).exists
  change 1 < r at hr
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  have hy (y : ℝ) (hy : y ∈ Ioo (-s) s) (i : Fin k) : q p i * y < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hy.2.trans hsr).le (bounds p i).1) (hq i)
  have hp (y : ℝ) (h : y ∈ Ioo (-s) s) : 0 < G p y :=
    Finset.prod_pos fun i _ => rpow_pos_of_pos (sub_pos.mpr (hy y h i)) _
  have hd (y : ℝ) (h : y ∈ Ioo (-s) s) :
      HasDerivAt (fun z => W p z / G p z) 0 y := by
    convert (dW p hr hq hsr h).div (dG p (hy y h)) (hp y h).ne' using 1
    ring
  have hm : x ∈ Ioo (-s) s := ⟨by linarith [hx.1], hx.2.trans_lt hs⟩
  have hz : (0 : ℝ) ∈ Ioo (-s) s := ⟨by linarith, by linarith⟩
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun z => W p z / G p z) (fun y h => (hd y h).differentiableAt.differentiableWithinAt)
    (fun y h => (hd y h).deriv) hm hz
  have ez : W p 0 = w p 0 := by
    rw [W, tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  rw [ez, show G p 0 = 1 by simp [G], div_one, div_eq_iff (hp x hm).ne'] at e
  convert (series p hr hq ((abs_lt.mpr hm).trans hsr)).hasSum using 1
  symm
  change W p x = _
  rw [e, initial, Real.exp_sum, G, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := sub_pos.mpr (bounds p i).2
  have h2 := sub_pos.mpr (hy x hm i)
  rw [div_rpow h1.le h2.le, rpow_neg h2.le, div_eq_mul_inv, mul_comm (Normal.shape p i),
    ← rpow_def_of_pos h1]

theorem normalized : HasSum (w p) 1 := by
  have h (i : Fin k) := (sub_pos.mpr (bounds p i).2).ne'
  simpa [div_self (h _)] using generating p (x := 1) ⟨zero_le_one, le_rfl⟩

variable (b : OrthonormalBasis (Normal.Index p) ℝ (Normal.Space p))

/-- The marginal transform uses s = 0, via transformF on the closed quadrant. -/
theorem marginal {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => w p n * (1 + 2 * m p * t) ^ (-(A p + n)))
      (∫ z, exp (-(t * Normal.Y p b z)) ∂Normal.standard (Normal.Index p)) := by
  let x := (1 + 2 * m p * t)⁻¹
  have hm := (minimum p).1
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by simp [mul_nonneg (by positivity : 0 ≤ 2*m p) ht])
  have e (n : ℕ) : w p n * (1 + 2 * m p * t) ^ (-(A p + n)) =
      w p n * x^n * x^(A p) := by
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
    change w p n * x^(A p + (n : ℝ)) = _
    rw [rpow_add hx, rpow_natCast]; ring
  simp_rw [e]
  have h := LaplaceModel.hat_f_transform p b 0 t
  rw [LaplaceModel.hat_f_sample, Laplace.transformF (Normal.shape_pos p)
    (fun i => (p.pos i).le) le_rfl ht] at h
  simp only [Laplace.K, zero_mul, zero_add] at h
  rw [h]
  convert (generating p (x := x) ⟨hx.le,hx1⟩).mul_right (x^(A p)) using 1
  rw [A, rpow_sum_of_pos hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hl := p.pos i
  have hd := sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right (bounds p i).1 hx1)
    (bounds p i).2)
  rw [← mul_rpow (div_nonneg (sub_pos.mpr (bounds p i).2).le hd.le) hx.le,
    Laplace.B, zero_add, rpow_neg (by positivity), ← inv_rpow (by positivity)]
  congr 1
  field_simp
  unfold q x
  field_simp
  ring

/-! Uniqueness on the positive half-line. Extend exp(-x) below zero by
2 - exp(x), so that a single bounded continuous function separates all of ℝ.
Its powers on either support are the Laplace kernels at natural arguments. -/

private def u (x : ℝ) := exp (-(max x 0)) + 1 - exp (min x 0)

private theorem u_strict : StrictAnti u := by
  intro x y h
  unfold u
  rcases le_total 0 x with hx | hx
  · simp only [max_eq_left hx, max_eq_left (hx.trans h.le),
      min_eq_right hx, min_eq_right (hx.trans h.le)]
    linarith [exp_lt_exp.mpr (neg_lt_neg h)]
  rcases le_total y 0 with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy, min_eq_left hx, min_eq_left hy]
    linarith [exp_lt_exp.mpr h]
  · rw [max_eq_right hx, max_eq_left hy, min_eq_left hx, min_eq_right hy, neg_zero]
    rcases hx.eq_or_lt with e | e
    · subst x; linarith [exp_lt_exp.mpr (neg_lt_zero.mpr h)]
    · linarith [exp_lt_exp.mpr e, exp_le_exp.mpr (neg_nonpos.mpr hy)]

open BoundedContinuousFunction in
private def U : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨u, by unfold u; fun_prop⟩ 2 (by
    intro x y
    have bnd (z : ℝ) : 0 ≤ u z ∧ u z ≤ 2 := by
      unfold u
      constructor <;> linarith [exp_pos (-(max z 0)), exp_pos (min z 0),
        exp_le_one_iff.mpr (min_le_right z 0),
        exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right z 0))]
    change dist (u x) (u y) ≤ 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [bnd x, bnd y])

open scoped Pointwise in
open BoundedContinuousFunction in
private theorem unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ᵐ x ∂μ, 0 ≤ x) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ t : ℝ, 0 ≤ t → (∫ x, exp (-(t*x)) ∂μ) = ∫ x, exp (-(t*x)) ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := StarAlgebra.adjoin ℝ {U})
  · intro x y hxy
    exact ⟨_, ⟨_, ⟨U, StarAlgebra.self_mem_adjoin_singleton ℝ U, rfl⟩, rfl⟩,
      fun e => hxy (u_strict.injective e)⟩
  intro g hg
  change g ∈ (StarAlgebra.adjoin ℝ {U}).toSubalgebra.toSubmodule at hg
  rw [StarAlgebra.adjoin_eq_span] at hg
  have e : star ({U} : Set (ℝ →ᵇ ℝ)) = {U} := by
    rw [Set.star_singleton]
    congr 1
  rw [e, union_self] at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := Submonoid.mem_closure_singleton.mp hf
    have he (x : ℝ) (hx : 0 ≤ x) : (U^n) x = exp (-(n*x)) := by
      rw [pow_apply, ← mul_neg, exp_nat_mul]
      change u x ^ n = _
      simp [u, max_eq_left hx, min_eq_right hx]
    exact (integral_congr_ae (hm.mono he)).trans ((h n (by positivity)).trans
      (integral_congr_ae (hn.mono he)).symm)
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [add_apply, integral_add (f.integrable _) (g.integrable _),
      hf, hg]
  | smul a f _ hf =>
    simp only [smul_apply, integral_smul, hf]

/-- Mathlib uses rate, the reciprocal of the scale. -/
def rate := 1 / (2 * m p)

theorem rate_pos : 0 < rate p := by
  have := (minimum p).1
  unfold rate
  positivity

theorem gamma_laplace {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ x, exp (-(t*x)) ∂gammaMeasure a (rate p)) = (1 + 2*m p*t)^(-a) := by
  have hr := rate_pos p
  have hm := (minimum p).1
  rw [gammaMeasure, show gammaPDF a (rate p) = (fun x => ENNReal.ofReal (gammaPDFReal a (rate p) x)) from rfl, integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal a _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h (x : ℝ) : (ENNReal.ofReal (gammaPDFReal a (rate p) x)).toReal • exp (-(t*x)) =
      (Ici (0 : ℝ)).indicator (fun z => (rate p ^ a / Gamma a) *
        (z^(a-1) * exp (-((rate p+t)*z)))) x := by
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx), gammaPDFReal, ite_eq_left hx, mul_assoc, ← exp_add]
      rw [show -(rate p*x) + -(t*x) = -((rate p+t)*x) by ring, mul_assoc]
    · simp [gammaPDFReal, hx]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi ha (add_pos_of_pos_of_nonneg hr ht),
    rpow_neg (by positivity), ← inv_rpow (by positivity)]
  have e : (1 + 2*m p*t)⁻¹ = rate p * (1/(rate p+t)) := by
    unfold rate
    field_simp
  rw [e, mul_rpow hr.le (by positivity)]
  have := (Gamma_pos_of_pos ha).ne'
  field_simp

def component (n : ℕ) := gammaMeasure (A p + n) (rate p)

instance component_prob (n : ℕ) : IsProbabilityMeasure (component p n) :=
  isProbabilityMeasure_gammaMeasure (add_pos_of_pos_of_nonneg (A_pos p) (by positivity))
    (rate_pos p)

def mixture := Measure.sum (fun n => ENNReal.ofReal (w p n) • component p n)

instance mixture_prob : IsProbabilityMeasure (mixture p) where
  measure_univ := by
    rw [mixture, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (nonneg p) (normalized p).summable,
      (normalized p).tsum_eq, ENNReal.ofReal_one]

private theorem support : ∀ᵐ x ∂mixture p, 0 ≤ x := by
  rw [ae_iff]
  change mixture p {x | ¬0 ≤ x} = 0
  simp only [not_le]
  change mixture p (Iio 0) = 0
  rw [mixture, Measure.sum_apply _ measurableSet_Iio]
  refine tsum_eq_zero_iff.mpr fun n => ?_
  rw [smul_apply, component, gammaMeasure, withDensity_apply _ measurableSet_Iio,
    lintegral_gammaPDF_of_nonpos le_rfl, smul_zero]

private theorem measurable_Y : Measurable (Normal.Y p b) :=
  (LaplaceModel.measurable_pair p b).snd

def lawY := (Normal.standard (Normal.Index p)).map (Normal.Y p b)

instance lawY_prob : IsProbabilityMeasure (lawY p b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_Y p b).aemeasurable).mpr inferInstance

theorem distribution : lawY p b = mixture p := by
  refine unique ?_ (support p) fun t ht => ?_
  · apply (ae_map_iff (measurable_Y p b).aemeasurable measurableSet_Ici).mpr
    filter_upwards with z
    exact Finset.sum_nonneg fun i _ => mul_nonneg (p.pos i).le
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [lawY, integral_map (measurable_Y p b).aemeasurable (by fun_prop)]
  have hi : Integrable (fun x => exp (-(t*x))) (mixture p) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    filter_upwards [support p] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))
  unfold mixture at hi ⊢
  rw [integral_sum_measure hi, ← (marginal p b ht).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (nonneg p n), smul_eq_mul,
    component, gamma_laplace p (add_pos_of_pos_of_nonneg (A_pos p) (by positivity)) ht]

theorem marginal_cdf (y : ℝ) :
    HasSum (fun n => w p n * cdf (component p n) y) (cdf (lawY p b) y) := by
  rw [distribution, cdf_eq_real, measureReal_def]
  have hs := measure_ne_top (mixture p) (Iic y)
  rw [mixture, Measure.sum_apply _ measurableSet_Iic] at hs ⊢
  rw [ENNReal.tsum_toReal_eq (fun n => (ne_top_of_tsum_ne_top hs n))]
  convert ENNReal.hasSum_toReal hs using 1
  funext n
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (nonneg p n),
    cdf_eq_real, measureReal_def]

/-- Unit-rate form of the regularized lower gamma CDF used by marginal_y. -/
def P (a z : ℝ) := cdf (gammaMeasure a 1) z

theorem component_cdf (n : ℕ) (y : ℝ) :
    cdf (component p n) y = P (A p + n) (y / (2*m p)) := by
  let a := A p + n
  have ha : 0 < a := add_pos_of_pos_of_nonneg (A_pos p) (by positivity)
  have hr := rate_pos p
  rw [component, P, cdf_gammaMeasure_eq_integral ha hr,
    cdf_gammaMeasure_eq_integral ha zero_lt_one,
    show y / (2*m p) = rate p * y by unfold rate; ring,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  let g := (Iic (rate p * y)).indicator (gammaPDFReal a 1)
  have he (x : ℝ) : (Iic y).indicator (gammaPDFReal a (rate p)) x = rate p * g (rate p*x) := by
    by_cases h : x ≤ y
    · unfold g
      rw [indicator_of_mem (mem_Iic.mpr h),
        indicator_of_mem (mem_Iic.mpr (mul_le_mul_of_nonneg_left h hr.le))]
      by_cases hx : 0 ≤ x
      · simp only [gammaPDFReal, hx, mul_nonneg hr.le hx, ite_true, one_rpow, one_mul,
          mul_rpow hr.le hx, rpow_sub_one hr.ne']
        field_simp
      · have hn := mul_neg_of_pos_of_neg hr (lt_of_not_ge hx)
        simp [gammaPDFReal, hx, hn.not_ge]
    · unfold g
      simp [h, (mul_lt_mul_of_pos_left (lt_of_not_ge h) hr).not_ge]
  change (∫ x, (Iic y).indicator (gammaPDFReal a (rate p)) x) = ∫ x, g x
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem step_pdf {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    gammaPDFReal (a+1) 1 x = x / a * gammaPDFReal a 1 x := by
  rcases hx.lt_or_gt with h | h
  · simp [gammaPDFReal, h.not_ge]
  · simp only [gammaPDFReal, h.le, ite_true, one_rpow, Gamma_add_one ha.ne',
      add_sub_cancel_right, rpow_sub_one h.ne']
    field_simp

/-- The two unit-rate densities cross at a. Compare lower tails below
the crossing and complementary upper tails above it. -/
theorem step_cdf {a : ℝ} (ha : 0 < a) (z : ℝ) : P (a+1) z ≤ P a z := by
  have ha' : 0 < a+1 := by positivity
  let := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let := isProbabilityMeasure_gammaMeasure ha' zero_lt_one
  rw [P, P, cdf_eq_real, cdf_eq_real]
  rcases le_total z a with hz | hz
  · apply ENNReal.toReal_mono (measure_ne_top (gammaMeasure a 1) _)
    rw [gammaMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic,
      withDensity_apply _ measurableSet_Iic]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
      ae_restrict_mem measurableSet_Iic] with x hx h
    apply ENNReal.ofReal_le_ofReal
    rw [step_pdf ha hx]
    exact mul_le_of_le_one_left (gammaPDFReal_nonneg ha zero_lt_one _)
      ((div_le_one ha).mpr ((mem_Iic.mp h).trans hz))
  · suffices hc : (gammaMeasure a 1).real (Iic z)ᶜ ≤ (gammaMeasure (a+1) 1).real (Iic z)ᶜ by
      rwa [measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ, probReal_univ, sub_le_sub_iff_left] at hc
    rw [compl_Iic]
    apply ENNReal.toReal_mono (measure_ne_top (gammaMeasure (a+1) 1) _)
    rw [gammaMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi,
      withDensity_apply _ measurableSet_Ioi]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal ?_
    have h := hz.trans_lt (mem_Ioi.mp hx)
    rw [step_pdf ha (ha.trans h).ne']
    exact le_mul_of_one_le_left (gammaPDFReal_nonneg ha zero_lt_one _)
      ((one_le_div ha).mpr h.le)

theorem antitone (y : ℝ) : Antitone (fun n => cdf (component p n) y) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [component_cdf, component_cdf, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact step_cdf (add_pos_of_pos_of_nonneg (A_pos p) (by positivity)) _

theorem remainder (y : ℝ) (N : ℕ) :
    cdf (lawY p b) y - ∑ n ∈ Finset.range N, w p n * cdf (component p n) y ∈
      Icc 0 (cdf (component p N) y) := by
  have h := marginal_cdf p b y
  have htail := (summable_nat_add_iff N).mpr h.summable
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine ⟨tsum_nonneg fun n => mul_nonneg (nonneg p _) (cdf_nonneg _ _), ?_⟩
  have hmajor := (normalized p).mul_right (cdf (component p N) y)
  rw [one_mul] at hmajor
  rw [← hmajor.tsum_eq]
  refine htail.tsum_le_tsum_of_inj (fun i => i+N) (by intro i j he; exact Nat.add_right_cancel he)
    (fun i _ => mul_nonneg (nonneg p _) (cdf_nonneg _ _)) ?_ hmajor.summable
  intro i
  exact mul_le_mul_of_nonneg_left (antitone p y (Nat.le_add_left N i)) (nonneg p _)

/-- Indices 0 through 256 are retained. The numerical test against 1e-15
is specific to the benchmark samples. -/
theorem marginal_y (y : ℝ) :
    cdf (lawY p b) y - ∑ n ∈ Finset.range 257, w p n * P (A p + n) (y / (2*m p)) ∈
      Icc 0 (P (A p + 257) (y / (2*m p))) := by
  simpa only [component_cdf, Nat.cast_ofNat] using remainder p b y 257

end HGM.Reference.GammaMixture
