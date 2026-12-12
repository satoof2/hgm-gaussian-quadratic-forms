module

public import HGM.Connection.Residue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
set_option maxHeartbeats 1000000


/-! Frobenius series for T4. Clearing the affine denominator in each row
turns the convolution into a one-step recurrence. -/
noncomputable section
open Filter Set Asymptotics
open scoped Topology Matrix
namespace HGM.Connection.Frobenius

section Series
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T U L : E →L[ℝ] E) (p : ℝ) (v : ℕ → E)

structure Rec : Prop where
  start : p • v 0 = T (v 0)
  step : ∀ n : ℕ, (p + n + 1) • v (n+1) - T (v (n+1)) =
    L (U (v n) - (p + n) • v n)

/-- A uniform inverse estimate, also for the enlarged logarithmic system. -/
theorem inverse_bound {q : ℝ} (hq : 0 < q) (h : 2 * ‖T‖ ≤ q) (x : E) :
    ‖x‖ ≤ 2 / q * ‖q • x - T x‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  have e := norm_sub_norm_le (q • x) (T x)
  rw [norm_smul, Real.norm_of_nonneg hq.le] at e
  nlinarith [T.le_opNorm x, mul_le_mul_of_nonneg_right h (norm_nonneg x)]

theorem growth (hv : Rec T U L p v) :
    ∀ᶠ n : ℕ in atTop, ‖v (n+1)‖ ≤ (4 * ‖L‖ + 1) * ‖v n‖ := by
  have ht : Tendsto (fun n : ℕ => p + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * ‖T‖)),
    ht.eventually (eventually_ge_atTop ‖U‖)] with n hn hu
  change 2 * ‖T‖ ≤ p + n at hn
  change ‖U‖ ≤ p + n at hu
  have hp := (norm_nonneg U).trans hu
  have hq : 0 < p + n + 1 := by linarith
  have h := inverse_bound T hq (by linarith) (v (n+1))
  rw [hv.step] at h
  refine h.trans ?_
  have he : ‖U (v n) - (p+n) • v n‖ ≤ (2 * (p+n+1)) * ‖v n‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hp]
    nlinarith [U.le_opNorm (v n), mul_le_mul_of_nonneg_right hu (norm_nonneg (v n)),
      norm_nonneg (v n)]
  refine le_trans (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg L))) (by positivity)) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hq]
  nlinarith [mul_nonneg hq.le (norm_nonneg (v n))]

def series (t : ℝ) := ∑' n : ℕ, t^n • v n
def slope (t : ℝ) := ∑' n : ℕ, ((n : ℝ) * t^(n-1)) • v n

theorem series_zero : series v 0 = v 0 := by
  rw [series, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

variable [CompleteSpace E]

theorem converges (hv : Rec T U L p v) :
    ∀ᶠ t in 𝓝 (0:ℝ), Summable (fun n : ℕ => t^n • v n) ∧
      Summable (fun n : ℕ => ((n : ℝ) * t^(n-1)) • v n) ∧
      HasDerivAt (series v) (slope v t) t := by
  let C := 4 * ‖L‖ + 1
  have hc : 0 < C := by unfold C; positivity
  let r := 1 / (4 * C)
  have hr : 0 < r := by unfold r; positivity
  have rc : r * C = 1/4 := by unfold r; field_simp
  have h0 := growth T U L p v hv
  have h1 : Summable (fun n : ℕ => r^n * ‖v n‖) := by
    apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
    filter_upwards [h0] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ r^n * r)).trans ?_
    change r^n * r * (C * _) ≤ _
    rw [mul_assoc (r^n), ← mul_assoc r, rc]
    nlinarith [show 0 ≤ r^n * ‖v n‖ by positivity]
  have h2 : Summable (fun n : ℕ => (n:ℝ) * r^(n-1) * ‖v n‖) := by
    apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
    filter_upwards [h0, eventually_ge_atTop 1] with n hn hn'
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
    have nn : (1:ℝ) ≤ n := by exact_mod_cast hn'
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show r^n = r^(n-1)*r by rw [← pow_succ, Nat.sub_add_cancel hn']]
    change _ * (C * _) ≤ _
    calc
      _ = ((n:ℝ)+1) * (r*C) * (r^(n-1) * ‖v n‖) := by ring
      _ ≤ _ := by
        rw [rc, mul_assoc (n:ℝ), ← mul_assoc (1/2:ℝ)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb (t : ℝ) (ht : t ∈ Ioo (-r) r) : |t| ≤ r := (abs_lt.mpr ht).le
  have hs (t : ℝ) (ht : t ∈ Ioo (-r) r) : Summable (fun n : ℕ => t^n • v n) := by
    apply Summable.of_norm_bounded h1
    intro n
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb t ht) _) (norm_nonneg _)
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      ‖((n:ℝ) * t^(n-1)) • v n‖ ≤ (n:ℝ) * r^(n-1) * ‖v n‖ := by
    rw [norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    gcongr
    exact hb t ht
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  exact ⟨hs t ht, .of_norm_bounded h2 (fun n => hd n t ht),
    hasDerivAt_tsum_of_isPreconnected (g := fun n t => t^n • v n)
      (g' := fun n t => ((n:ℝ) * t^(n-1)) • v n) h2 isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun n y _ => (hasDerivAt_pow n y).smul_const _) hd ht (hs t ht) ht⟩


def euler (t : ℝ) := p • series v t + t • slope v t

theorem summed (hv : Rec T U L p v) :
    ∀ᶠ t in 𝓝 (0:ℝ), euler p v t - T (series v t) =
      t • L (U (series v t) - euler p v t) := by
  filter_upwards [converges T U L p v hv] with t ht
  have hs : HasSum (fun n : ℕ => t^n • v n) (series v t) := ht.1.hasSum
  have hd : HasSum (fun n : ℕ => ((n:ℝ)*t^(n-1)) • v n) (slope v t) := ht.2.1.hasSum
  have he : HasSum (fun n : ℕ => t^n • ((p+n) • v n)) (euler p v t) := by
    refine HasSum.congr_fun ((hs.const_smul p).add (hd.const_smul t)) fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ, smul_smul, ← add_smul]
      congr 1
      ring
  have ha := (hasSum_nat_add_iff' 1).mpr (he.sub (T.hasSum hs))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, Nat.cast_zero,
    add_zero, hv.start, sub_self, sub_zero] at ha
  refine ha.unique (HasSum.congr_fun (((L.hasSum ((U.hasSum hs).sub he))).const_smul t) ?_)
  intro n
  simp only [map_smul, ← smul_sub, smul_smul t, Nat.cast_add, Nat.cast_one, ← add_assoc,
    hv.step, pow_succ', map_sub]

end Series

abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Pair (k : ℕ) := Vec k × Vec k
variable {k : ℕ} (s : Spectrum k) (j : Fin k) (σ : ℝ)

def mat (A : Matrix (Fin k) (Fin k) ℝ) : Vec k →L[ℝ] Vec k :=
  A.mulVecLin.toContinuousLinearMap

def lift (A : Vec k →L[ℝ] Vec k) : Pair k →L[ℝ] Pair k :=
  let f := ContinuousLinearMap.fst ℝ (Vec k) (Vec k)
  let g := ContinuousLinearMap.snd ℝ (Vec k) (Vec k)
  (A.comp f - g).prod (A.comp g)

def T := lift (mat (R s j))
def U := lift (mat (Matrix.of (row s)))
def L : Pair k →L[ℝ] Pair k :=
  let d := mat (Matrix.diagonal (fun i => σ / (s.lam j - s.lam i)))
  d.prodMap d

def inv (q : ℝ) (x : Vec k) : Vec k :=
  q⁻¹ • (x + (q - rho s j)⁻¹ • mat (R s j) x)

theorem sq (x : Vec k) :
    mat (R s j) (mat (R s j) x) = rho s j • mat (R s j) x := by
  change R s j *ᵥ R s j *ᵥ x = rho s j • (R s j *ᵥ x)
  rw [Matrix.mulVec_mulVec, ← pow_two, R_sq, Matrix.smul_mulVec]

theorem inv_eq {q : ℝ} (hq : q ≠ 0) (hr : q ≠ rho s j) (x : Vec k) :
    q • inv s j q x - mat (R s j) (inv s j q x) = x := by
  rw [inv, smul_inv_smul₀ hq, map_smul, map_add, map_smul, sq]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd := sub_ne_zero.mpr hr
  field_simp
  ring

/-- At resonance the obstruction becomes the log coefficient. -/
def solve (q : ℝ) (y : Pair k) : Pair k :=
  if q = rho s j then (q⁻¹ • y.1, q⁻¹ • mat (R s j) y.1)
  else
    let b := inv s j q y.2
    (inv s j q (y.1 - b), b)

theorem solve_eq {q : ℝ} (hq : q ≠ 0) (y : Pair k) (hy : q = rho s j → y.2 = 0) :
    q • solve s j q y - T s j (solve s j q y) = y := by
  change (q • (solve s j q y).1 - (mat (R s j) (solve s j q y).1 - (solve s j q y).2),
    q • (solve s j q y).2 - mat (R s j) (solve s j q y).2) = y
  by_cases h : q = rho s j
  · apply Prod.ext
    · simp only [solve, ite_eq_left h, smul_inv_smul₀ hq, map_smul, sub_self, sub_zero]
    · simp only [solve, ite_true, map_smul, sq, ← h, inv_smul_smul₀ hq, smul_inv_smul₀ hq,
        sub_self, hy h]
  · simp only [solve, ite_eq_right h, ← sub_add, inv_eq s j hq h, sub_add_cancel]

def coeff (p : ℝ) (w : Pair k) : ℕ → Pair k
  | 0 => w
  | n+1 => solve s j (p+n+1) (L s j σ (U s (coeff p w n) - (p+n) • coeff p w n))

theorem L_apply (x : Pair k) (i : Fin k) :
    (L s j σ x).1 i = σ / (s.lam j - s.lam i) * x.1 i ∧
    (L s j σ x).2 i = σ / (s.lam j - s.lam i) * x.2 i := by
  change (Matrix.diagonal (fun i => σ / (s.lam j - s.lam i)) *ᵥ x.1) i = _ ∧ (Matrix.diagonal (fun i => σ / (s.lam j - s.lam i)) *ᵥ x.2) i = _
  simp [Matrix.mulVec_diagonal]


theorem log_zero {p : ℝ} {w : Pair k} (hw : w.2 = 0) (n : ℕ)
    (hn : ∀ m : ℕ, 0 < m → m ≤ n → p + m ≠ rho s j) :
    (coeff s j σ p w n).2 = 0 := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    have h : p + n + 1 ≠ rho s j := by
      simpa [add_assoc] using! hn (n+1) (by omega) le_rfl
    have h₀ := ih fun m hm hm' => hn m hm (by omega)
    have hz : (L s j σ (U s (coeff s j σ p w n) - (p+n) • coeff s j σ p w n)).2 = 0 := by
      ext i
      rw [(L_apply s j σ _ i).2]
      change _ * (mat (Matrix.of (row s)) (coeff s j σ p w n).2 -
        (p+n) • (coeff s j σ p w n).2) i = 0
      simp [h₀]
    rw [coeff, solve, ite_eq_right h]
    simp only [hz, inv, map_zero, smul_zero, add_zero]

theorem recurrence {p : ℝ} {w : Pair k} (hp : 0 ≤ p) (hw : p • w = T s j w)
    (hb : p < rho s j → w.2 = 0) :
    Rec (T s j) (U s) (L s j σ) p (coeff s j σ p w) := by
  refine ⟨hw, fun n => ?_⟩
  rw [coeff]
  refine solve_eq s j (by positivity) _ fun he => ?_
  have hz := log_zero s j σ (p := p) (hb (by linarith)) n (fun m _ hm => by
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
    linarith)
  ext i
  rw [(L_apply s j σ _ i).2]
  change _ * (mat (Matrix.of (row s)) (coeff s j σ p w n).2 -
    (p+n) • (coeff s j σ p w n).2) i = 0
  simp [hz]

def power (i : Fin k) := if i = j then rho s j else 0
def shift (i : Fin k) := if i = j then 0 else -row s j i / rho s j
def logWeight (i : Fin k) := if rho s j = 0 then row s j i else 0

def basis (i : Fin k) : Vec k := Pi.single i 1

def seed (i : Fin k) : Pair k :=
  (basis i + shift s j i • basis j, logWeight s j i • basis j)

theorem seed_j : seed s j j = (basis j, 0) := by
  have h : row s j j = rho s j := by simp [row, rho]; ring
  by_cases hz : rho s j = 0 <;> simp [seed, shift, logWeight, h, hz]

theorem seed_eq (i : Fin k) : power s j i • seed s j i = T s j (seed s j i) := by
  have h (l : Fin k) : mat (R s j) (basis l) = row s j l • basis j := R_single s j l
  have he : mat (R s j) (basis j) = rho s j • basis j := R_eigen s j
  change _ = (mat (R s j) (seed s j i).1 - (seed s j i).2, mat (R s j) (seed s j i).2)
  by_cases hi : i = j
  · subst i
    simp [seed_j, power, he]
  by_cases hz : rho s j = 0
  · simp [seed, power, hi, shift, logWeight, hz, map_smul, h i, he]; rfl
  · simp [seed, power, hi, shift, logWeight, hz, map_smul, h i, he, smul_smul,
      div_mul_cancel₀ _ hz]; rfl

def v (i : Fin k) := coeff s j σ (power s j i) (seed s j i)

theorem rec_v (hj : Internal j) (i : Fin k) :
    Rec (T s j) (U s) (L s j σ) (power s j i) (v s j σ i) := by
  have hn := rho_nonneg s j hj
  apply recurrence _ _ _ (by unfold power; split <;> simp [hn]) (seed_eq s j i)
  intro h
  have hz : rho s j ≠ 0 := by unfold power at h; split at h <;> linarith
  simp [seed, logWeight, hz]


def eval (t : ℝ) : Pair k →L[ℝ] Vec k :=
  ContinuousLinearMap.fst ℝ (Vec k) (Vec k) + Real.log t • ContinuousLinearMap.snd ℝ _ _

theorem eval_lift (A : Vec k →L[ℝ] Vec k) (t : ℝ) (x : Pair k) :
    eval t (lift A x) = A (eval t x) - x.2 := by
  change A x.1 - x.2 + Real.log t • A x.2 = A (x.1 + Real.log t • x.2) - x.2
  rw [map_add, map_smul]
  abel

theorem eval_L (t : ℝ) (x : Pair k) (i : Fin k) :
    eval t (L s j σ x) i = σ / (s.lam j - s.lam i) * eval t x i := by
  change (L s j σ x).1 i + Real.log t * (L s j σ x).2 i =
    _ * (x.1 i + Real.log t * x.2 i)
  rw [(L_apply s j σ x i).1, (L_apply s j σ x i).2]
  ring

theorem pair_deriv {f : ℝ → Pair k} {t : ℝ} {d : Pair k} (hd : HasDerivAt f d t) :
    HasDerivAt (fun x => (f x).1) d.1 t ∧ HasDerivAt (fun x => (f x).2) d.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ (Vec k) (Vec k)).hasFDerivAt.comp_hasDerivAt _ hd,
   (ContinuousLinearMap.snd ℝ (Vec k) (Vec k)).hasFDerivAt.comp_hasDerivAt _ hd⟩

def sol (i : Fin k) (t : ℝ) : Vec k :=
  t ^ power s j i • eval t (series (v s j σ i) t)

theorem eval_deriv {f : ℝ → Pair k} {t : ℝ} {d : Pair k} (p : ℝ)
    (ht : 0 < t) (hd : HasDerivAt f d t) :
    HasDerivAt (fun x => x ^ p • eval x (f x))
      ((t ^ p / t) • (eval t (p • f t + t • d) + (f t).2)) t := by
  obtain ⟨ha,hb⟩ := pair_deriv hd
  have h := (Real.hasDerivAt_rpow_const (p := p) (.inl ht.ne')).smul
    (ha.add ((Real.hasDerivAt_log ht.ne').smul hb))
  convert! h using 1
  ext i
  change (t ^ p / t) * ((p * (f t).1 i + t * d.1 i +
    Real.log t * (p * (f t).2 i + t * d.2 i)) + (f t).2 i) = _
  simp only [Pi.smul_apply',
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.rpow_sub_one ht.ne']
  field_simp
  ring

def A (u : ℝ) := u⁻¹ • R s j + B s j u

theorem A_apply (u : ℝ) (x : Vec k) (i : Fin k) :
    (A s j u *ᵥ x) i = mat (Matrix.of (row s)) x i / (s.lam j + u - s.lam i) := by
  change (∑ l, A s j u i l * x l) = (∑ l, row s i l * x l) / _
  simp only [A, split_entry, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem R_apply (x : Vec k) (i : Fin k) :
    mat (R s j) x i = if i = j then mat (Matrix.of (row s)) x i else 0 := by
  change (∑ l, R s j i l * x l) = if i = j then (∑ l, row s i l * x l) else 0
  by_cases h : i = j <;> simp [R, Matrix.vecMulVec_apply, h]

theorem regular : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : Fin k, i ≠ j →
    s.lam j + σ*t - s.lam i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  by_cases h : i = j
  · exact .of_forall fun _ hn => (hn h).elim
  have hn : s.lam j + σ*0 - s.lam i ≠ 0 := by
    simpa using! sub_ne_zero.mpr (s.ordered.injective.ne (Ne.symm h))
  exact ((show Continuous (fun t => s.lam j + σ*t - s.lam i) by fun_prop).continuousAt.eventually_ne hn).mono fun _ ht _ => ht

theorem unscale {t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t)
    (hr : ∀ i : Fin k, i ≠ j → s.lam j + σ*t - s.lam i ≠ 0)
    (x y : Pair k) (h : y - T s j x = t • L s j σ (U s x - y)) :
    eval t y + x.2 = (σ*t) • (A s j (σ*t) *ᵥ eval t x) := by
  ext i
  have he := congrArg (fun z => eval t z i) h
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    T, U, eval_lift, eval_L, R_apply] at he
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A_apply]
  by_cases hi : i = j
  · subst i
    simp at he
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (mul_ne_zero hσ ht.ne')]
    linarith
  · rw [ite_eq_right hi] at he
    have hn := sub_ne_zero.mpr (s.ordered.injective.ne (Ne.symm hi))
    field_simp at he
    rw [← mul_div_assoc, eq_div_iff (hr i hi)]
    linarith

theorem solves_rec {w : ℕ → Pair k} {p : ℝ}
    (h : Rec (T s j) (U s) (L s j σ) p w) (hσ : σ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (fun x => x ^ p • eval x (series w x))
      (σ • (A s j (σ*t) *ᵥ (t ^ p • eval t (series w t)))) t := by
  filter_upwards [self_mem_nhdsWithin, (regular s j σ).filter_mono nhdsWithin_le_nhds,
    (summed _ _ _ _ _ h).filter_mono nhdsWithin_le_nhds,
    (converges _ _ _ _ _ h).filter_mono nhdsWithin_le_nhds] with t ht hr he hd
  have hpos : 0 < t := ht
  have hh := eval_deriv p hpos hd.2.2
  rw [← euler, unscale s j σ hσ hpos hr _ _ he, smul_smul] at hh
  rw [Matrix.mulVec_smul, smul_smul, show σ * t ^ p =
    t ^ p / t * (σ*t) by field_simp]
  exact hh


/-- Solution on the ray u = σ t. Choose σ = ±1 for t = |u|. -/
theorem solves (hj : Internal j) (hσ : σ ≠ 0) (i : Fin k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (sol s j σ i)
      (σ • (A s j (σ*t) *ᵥ sol s j σ i t)) t :=
  solves_rec s j σ (rec_v s j σ hj i) hσ

def a (i : Fin k) (t : ℝ) := (series (v s j σ i) t).1
def b (i : Fin k) (t : ℝ) := (series (v s j σ i) t).2

theorem initial (i : Fin k) :
    (a s j σ i 0, b s j σ i 0) = seed s j i := by
  simp only [a, b, series_zero, v, coeff]

theorem at_zero (hj : Internal j) (i : Fin k) :
    HasDerivAt (a s j σ i) (slope (v s j σ i) 0).1 0 ∧
    HasDerivAt (b s j σ i) (slope (v s j σ i) 0).2 0 :=
  pair_deriv (converges _ _ _ _ _ (rec_v s j σ hj i)).self_of_nhds.2.2

theorem logWeight_j : logWeight s j j = 0 := by
  have h : row s j j = rho s j := by simp [row, rho]; ring
  simp [logWeight, h]

theorem no_log (hj : Internal j) (i : Fin k) (hb : logWeight s j i = 0)
    (hn : ∀ m : ℕ, 0 < m → power s j i + m ≠ rho s j) :
    ∀ᶠ t in 𝓝 (0:ℝ), b s j σ i t = 0 := by
  filter_upwards [converges _ _ _ _ _ (rec_v s j σ hj i)] with t ht
  change ContinuousLinearMap.snd ℝ (Vec k) (Vec k) (∑' n : ℕ, t^n • v s j σ i n) = 0
  rw [ContinuousLinearMap.map_tsum _ ht.1]
  refine (HasSum.congr_fun (show HasSum (fun _ : ℕ => (0 : Vec k)) 0 from hasSum_zero) ?_).tsum_eq
  intro n
  have h : (v s j σ i n).2 = 0 :=
    log_zero s j σ (by simp [seed, hb]) n (fun m hm _ => hn m hm)
  change t^n • (v s j σ i n).2 = 0
  rw [h, smul_zero]

theorem leading (hj : Internal j) :
    (∀ᶠ t in 𝓝 (0:ℝ), sol s j σ j t = t ^ rho s j • a s j σ j t) ∧
    (fun t => a s j σ j t - basis j) =O[𝓝 (0:ℝ)] (fun t => t) := by
  constructor
  · have h := no_log s j σ hj j (logWeight_j s j) (by
      intro m hm
      simp [power, hm.ne'])
    filter_upwards [h] with t ht
    change t ^ power s j j • (a s j σ j t + Real.log t • b s j σ j t) = _
    simp [ht, power]
  · have h := (at_zero s j σ hj j).1.isBigO_sub
    have he : a s j σ j 0 = basis j := congrArg Prod.fst ((initial s j σ j).trans (seed_j s j))
    simpa only [he, sub_zero] using! h

theorem log_limit {g : ℝ → Vec k} {d : Vec k} (hg : HasDerivAt g d 0) (h0 : g 0 = 0) :
    Tendsto (fun t => Real.log t • g t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := hg.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simp only [zero_add, h0, sub_zero] at h
  have hl : Tendsto (fun t => t * Real.log t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have he := hl.smul h
  rw [zero_smul] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [smul_smul, mul_comm t, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- Subtract the leading logarithm before taking the limit of the frame. -/
def frame (t : ℝ) (i : Fin k) : Vec k :=
  a s j σ i t + Real.log t • (b s j σ i t - logWeight s j i • a s j σ j t)

theorem frame_limit (hj : Internal j) :
    Tendsto (frame s j σ) (𝓝[>] (0:ℝ)) (𝓝 (fun i => (seed s j i).1)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hi := at_zero s j σ hj i
  have h := log_limit (hi.2.sub ((at_zero s j σ hj j).1.const_smul (logWeight s j i))) (by
    have ha : a s j σ j 0 = basis j := congrArg Prod.fst ((initial s j σ j).trans (seed_j s j))
    have hb : b s j σ i 0 = (seed s j i).2 := congrArg Prod.snd (initial s j σ i)
    simp [ha, hb, seed])
  have he := (hi.1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).add h
  rw [add_zero, show a s j σ i 0 = (seed s j i).1 from congrArg Prod.fst (initial s j σ i)] at he
  exact he

theorem seed_independent : LinearIndependent ℝ (fun i => (seed s j i).1) := by
  have hb : LinearIndependent ℝ (basis (k := k)) := by
    simpa only [funext (Pi.basisFun_apply ℝ (Fin k)), basis] using!
      (Pi.basisFun ℝ (Fin k)).linearIndependent
  exact (linearIndependent_add_smul_iff (v := basis) (c := shift s j)
    (i := j) (by simp [shift])).mpr hb

theorem independent (hj : Internal j) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), LinearIndependent ℝ (fun i => sol s j σ i t) := by
  have hn := no_log s j σ hj j (logWeight_j s j) (by
    intro m hm
    simp [power, hm.ne'])
  filter_upwards [(frame_limit s j σ hj).eventually (seed_independent s j).eventually,
    hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hz hp
  let c := fun i => Real.log t * logWeight s j i
  have hc : c j = 0 := by simp [c, logWeight_j]
  have h := (linearIndependent_add_smul_iff (v := frame s j σ t) hc).mpr ht
  have he : frame s j σ t + (fun i => c i • frame s j σ t j) =
      fun i => eval t (series (v s j σ i) t) := by
    funext i
    change frame s j σ t i + c i • frame s j σ t j =
      a s j σ i t + Real.log t • b s j σ i t
    simp only [frame, hz, logWeight_j, zero_smul, sub_zero, smul_zero, add_zero, c, smul_sub,
      ← mul_smul]
    abel
  rw [he] at h
  have hpos : 0 < t := hp
  exact h.units_smul (fun i => Units.mk0 (t ^ power s j i) (Real.rpow_pos_of_pos hpos _).ne')


/-- Any vector in the kernel supplies a zero-exponent solution. For ρ = 0,
a preimage of eⱼ instead supplies the extra column with log coefficient eⱼ. -/
theorem zero_exponent {w : Vec k} {c : ℝ} (hσ : σ ≠ 0)
    (hw : R s j *ᵥ w = c • basis j) (hc : rho s j ≠ 0 → c = 0) :
    let u := coeff s j σ 0 (w, c • basis j)
    Rec (T s j) (U s) (L s j σ) 0 u ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (fun x => eval x (series u x))
      (σ • (A s j (σ*t) *ᵥ eval t (series u t))) t := by
  have hs : (0:ℝ) • (w, c • basis j) = T s j (w, c • basis j) := by
    change _ = (R s j *ᵥ w - c • basis j, mat (R s j) (c • basis j))
    have he : mat (R s j) (basis j) = rho s j • basis j := R_eigen s j
    by_cases h : rho s j = 0
    · simp [hw, map_smul, he, h]; rfl
    · simp [hw, hc h]; rfl
  have h := recurrence s j σ le_rfl hs (fun hp => by simp [hc hp.ne'])
  refine ⟨h, ?_⟩
  simpa only [Real.rpow_zero, one_smul] using! solves_rec s j σ h hσ

theorem kernel_seed {i : Fin k} (hi : i ≠ j) (hr : rho s j ≠ 0) :
    R s j *ᵥ (seed s j i).1 = 0 := by
  have h : mat (R s j) (seed s j i).1 - (seed s j i).2 =
      power s j i • (seed s j i).1 := congrArg Prod.fst (seed_eq s j i).symm
  have hb : (seed s j i).2 = 0 := by simp [seed, logWeight, hr]
  rw [hb, sub_zero, power, ite_eq_right hi, zero_smul] at h
  exact h

private theorem propagate {q c : ℝ} (hn : q+1 ≠ rho s j) {x y : Pair k}
    (hx : x.2 = c • y.1) (hy : y.2 = 0) :
    (solve s j (q+1) (L s j σ (U s x - q • x))).2 =
      c • (solve s j (q+1) (L s j σ (U s y - q • y))).1 := by
  let f := mat (Matrix.diagonal (fun i => σ / (s.lam j - s.lam i)))
  let g := mat (Matrix.of (row s))
  have hy' : (L s j σ (U s y - q • y)).2 = 0 := by
    change f (g y.2 - q • y.2) = 0
    simp [hy]
  have he : (L s j σ (U s x - q • x)).2 = c • (L s j σ (U s y - q • y)).1 := by
    change f (g x.2 - q • x.2) = c • f (g y.1 - y.2 - q • y.1)
    rw [hx, hy, sub_zero, map_smul, smul_comm q c, ← smul_sub, map_smul]
  simp only [solve, ite_eq_right hn, he, hy', inv, map_zero, smul_zero, add_zero, sub_zero,
    map_smul]
  module

theorem log_coeff {i : Fin k} (hi : i ≠ j) {N : ℕ} (hr : rho s j = N) :
    ∃ c : ℝ, (∀ m < N, (v s j σ i m).2 = 0) ∧
      ∀ n, (v s j σ i (n+N)).2 = c • (v s j σ j n).1 := by
  have h0 : ∀ m < N, (v s j σ i m).2 = 0 := by
    intro m hm
    have hn : rho s j ≠ 0 := by rw [hr]; exact_mod_cast (show N ≠ 0 by omega)
    apply log_zero s j σ (by simp [seed, logWeight, hn])
    intro l _ hl
    simp only [power, ite_eq_right hi, zero_add, hr]
    exact ne_of_lt (by exact_mod_cast hl.trans_lt hm)
  have base : ∃ c : ℝ, (v s j σ i N).2 = c • basis j := by
    cases N with
    | zero => exact ⟨logWeight s j i, rfl⟩
    | succ m =>
      have hq : power s j i + m + 1 = rho s j := by simp [power, hi, hr]
      unfold v
      rw [coeff, solve, ite_eq_left hq]
      generalize L s j σ _ = z
      refine ⟨(power s j i + m + 1)⁻¹ * mat (Matrix.of (row s)) z.1 j, ?_⟩
      ext l
      by_cases hl : l = j
      · subst l
        simp [basis, R_apply]
      · simp [basis, R_apply, hl]
  obtain ⟨c,hc⟩ := base
  refine ⟨c,h0,?_⟩
  intro n
  induction n with
  | zero =>
    simpa only [zero_add, v, coeff, seed_j] using! hc
  | succ n ih =>
    have hz : (v s j σ j n).2 = 0 := by
      apply log_zero s j σ (by rw [seed_j])
      intro l hl _
      simp [power, hl.ne']
    rw [Nat.succ_add]
    unfold v
    rw [coeff, coeff]
    rw [show power s j i + ((n+N:ℕ):ℝ) = power s j j + n by simp [power, hi, hr, add_comm]]
    exact propagate s j σ (by simp [power]; linarith) ih hz


private theorem sum_shift {f g : ℕ → Pair k} {N : ℕ} {c t : ℝ}
    (h0 : ∀ m < N, (f m).2 = 0) (hc : ∀ n, (f (n+N)).2 = c • (g n).1)
    (hf : Summable (fun n : ℕ => t^n • f n)) (hg : Summable (fun n : ℕ => t^n • g n)) :
    (series f t).2 = (t^N*c) • (series g t).1 := by
  have h₁ := (ContinuousLinearMap.snd ℝ (Vec k) (Vec k)).hasSum hf.hasSum
  simp only [map_smul] at h₁
  change HasSum (fun n : ℕ => t^n • (f n).2) ((series f t).2) at h₁
  have h₂ := (ContinuousLinearMap.fst ℝ (Vec k) (Vec k)).hasSum hg.hasSum
  simp only [map_smul] at h₂
  change HasSum (fun n : ℕ => t^n • (g n).1) ((series g t).1) at h₂
  have he : (series f t).2 = (t^N * c) • (series g t).1 := by
    have hs := (hasSum_nat_add_iff' N).mpr h₁
    rw [Finset.sum_eq_zero (fun m hm => by rw [h0 m (Finset.mem_range.mp hm), smul_zero]),
      sub_zero] at hs
    refine hs.unique (HasSum.congr_fun (h₂.const_smul (t^N*c)) ?_)
    intro n
    rw [hc, pow_add, smul_smul, smul_smul]
    congr 1
    ring
  exact he

theorem resonant (hj : Internal j) {i : Fin k} (hi : i ≠ j) {N : ℕ} (hr : rho s j = N) :
    ∃ c : ℝ, (N = 0 → c = row s j i) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      sol s j σ i t = a s j σ i t + (c * Real.log t) • sol s j σ j t := by
  obtain ⟨c,h0,hc⟩ := log_coeff s j σ hi hr
  refine ⟨c, ?_, ?_⟩
  · intro hn
    subst N
    have h := congrFun (hc 0) j
    simp [v, coeff, seed, basis, logWeight, shift, hr] at h
    exact h.symm
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [(leading s j σ hj).1, converges _ _ _ _ _ (rec_v s j σ hj i),
    converges _ _ _ _ _ (rec_v s j σ hj j)] with t ht hi' hj'
  have he : b s j σ i t = (t^N*c) • a s j σ j t := sum_shift h0 hc hi'.1 hj'.1
  change t ^ power s j i • (a s j σ i t + Real.log t • b s j σ i t) = _
  rw [power, ite_eq_right hi, Real.rpow_zero, one_smul, he, ht, hr, Real.rpow_natCast,
    smul_smul, smul_smul]
  rw [show Real.log t * (t^N*c) = c * Real.log t * t^N by ring]

theorem nonresonant (hj : Internal j) (hr : ∀ n : ℕ, rho s j ≠ n)
    {i : Fin k} (hi : i ≠ j) :
    ∀ᶠ t in 𝓝 (0:ℝ), sol s j σ i t = a s j σ i t := by
  have hn : rho s j ≠ 0 := by simpa using! hr 0
  have h := no_log s j σ hj i (by simp [logWeight, hn]) (fun m _ => by
    simpa [power, hi] using! (hr m).symm)
  filter_upwards [h] with t ht
  change t ^ power s j i • (a s j σ i t + Real.log t • b s j σ i t) = _
  simp [ht, power, hi]

/-- The original (non-augmented) inverse has the same large-order bound. -/
theorem inv_large (p : ℝ) (hp : 0 ≤ p) :
    ∀ᶠ m : ℕ in atTop, ∀ x : Vec k, ‖inv s j (p+m) x‖ ≤ 2 / (m:ℝ) * ‖x‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 * ‖mat (R s j)‖)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (rho s j)),
    eventually_gt_atTop 0] with m hm hr hm' x
  have hpos : (0:ℝ) < m := by exact_mod_cast hm'
  have h := inverse_bound (mat (R s j)) (q := p+m) (by positivity) (by linarith)
    (inv s j (p+m) x)
  rw [inv_eq s j (by positivity) (by linarith)] at h
  refine h.trans ?_
  gcongr
  linarith

theorem fundamental (hj : Internal j) (hσ : σ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), LinearIndependent ℝ (fun i => sol s j σ i t) ∧
      ∀ i, HasDerivAt (sol s j σ i) (σ • (A s j (σ*t) *ᵥ sol s j σ i t)) t :=
  (independent s j σ hj).and (eventually_all.mpr (solves s j σ hj hσ))

end HGM.Connection.Frobenius
