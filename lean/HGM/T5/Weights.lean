module

public import HGM.T5.Distributions
public import HGM.Probability
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set Filter HGM.Normal ProbabilityTheory
open scoped ContDiff

namespace HGM.T5.Weights

abbrev Plane := HGM.Weak.Plane
abbrev ex : Plane := (1,0)
abbrev ey : Plane := (0,1)
abbrev Xop := coord (ContinuousLinearMap.fst ℝ ℝ ℝ)
abbrev Yop := coord (ContinuousLinearMap.snd ℝ ℝ ℝ)

variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))

abbrev law := standard (Index s)
def point (w : Space s) : Plane := (X s b w, Y s b w)

theorem measurable_point : Measurable (point s b) :=
  (Finset.measurable_sum _ fun i _ => measurable_R s b i).prodMk
    (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_R s b i))

theorem int_R (i : Fin k) : Integrable (R s b i) (law s) := by
  suffices Integrable (fun x : ℝ => x) ((law s).map (R s b i)) from
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_R s b i).aemeasurable).mp this
  unfold law
  rw [R_law]
  let n := s.mult i
  have hi : Integrable (fun x : ℝ => x * ChiSq.density n x) := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp (ChiSq.integrable_weighted n)
    intro x hx
    change 0 < x
    by_contra h
    apply hx
    rcases (not_lt.mp h).eq_or_lt with he|hl
    · simp [he]
    · simp [ChiSq.density, gammaPDFReal, not_le.mpr hl]
  have hm : Measurable (gammaPDF (n/2) (1/2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [chi, gammaMeasure, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp : (0:ℝ) < n := by exact_mod_cast s.mult_pos i
  have hn := gammaPDFReal_nonneg (show 0 < (n:ℝ)/2 by positivity) (show (0:ℝ) < 1/2 by norm_num)
  simpa only [gammaPDF, ENNReal.toReal_ofReal (hn _), smul_eq_mul, ChiSq.density,
    mul_comm] using hi

def cdf (q : Space s → ℝ) (z : Plane) := ∫ w in event s b z.1 z.2, q w ∂law s

private theorem meas_le :
    MeasurableSet {p : Space s × Plane | point s b p.1 ≤ p.2} :=
  measurableSet_le ((measurable_point s b).comp measurable_fst) measurable_snd

theorem local_cdf {q : Space s → ℝ} (hm : Measurable q) (hi : Integrable q (law s)) :
    LocallyIntegrable (cdf s b q) volume := by
  have he (z : Plane) : cdf s b q z =
      ∫ w, ({p : Space s × Plane | point s b p.1 ≤ p.2}.indicator
        (fun p => q p.1)) (w,z) ∂law s := by
    rw [cdf, ← integral_indicator (measurable_event s b _ _)]
    rfl
  refine (locallyIntegrable_const (∫ w, ‖q w‖ ∂law s)).mono ?_ ?_
  · simp_rw [show cdf s b q = _ from funext he]
    exact (((hm.comp measurable_fst).indicator (meas_le s b)).stronglyMeasurable.integral_prod_left'
      (μ := law s)).aestronglyMeasurable
  · exact Eventually.of_forall fun z =>
      (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
          (Real.le_norm_self _))

def H (φ : Test Plane) (p : Plane) := ∫ z in Ici p, φ.val z

private theorem swap {q : Space s → ℝ} (hi : Integrable q (law s)) (φ : Test Plane) :
    (∫ z, cdf s b q z • φ.val z) = ∫ w, q w • H φ (point s b w) ∂law s ∧
    Integrable (fun w => q w • H φ (point s b w)) (law s) := by
  let f := fun (w : Space s) (z : Plane) => if point s b w ≤ z then q w • φ.val z else 0
  have h : Integrable (Function.uncurry f) ((law s).prod volume) := by
    convert (hi.smul_prod ((smooth φ).continuous.integrable_of_hasCompactSupport (μ := (volume : Measure Plane))
      (compact φ))).indicator (meas_le s b) using 1
    funext p
    simp [f, indicator, Function.uncurry]
  have hw (w) : (∫ z, f w z) = q w • H φ (point s b w) := by
    rw [H, ← integral_indicator measurableSet_Ici, ← integral_smul]
    simp [f, indicator]
  constructor
  · simp_rw [← hw]
    rw [integral_integral_swap h]
    apply integral_congr_ae
    filter_upwards with z
    rw [cdf, ← integral_indicator (measurable_event s b _ _), ← integral_smul_const]
    have he : event s b z.1 z.2 = {w | point s b w ≤ z} := rfl
    simp [he, f, indicator]
  · simpa only [Function.uncurry_apply_pair, hw] using h.integral_prod_left

theorem local_F : LocallyIntegrable (fun z : Plane => Normal.F s b z.1 z.2) volume := by
  have h := local_cdf s b (measurable_const (a := (1:ℝ))) (integrable_const _)
  unfold cdf at h
  simpa [Normal.F, law, setIntegral_const] using h

theorem local_G (i : Fin k) :
    LocallyIntegrable (fun z : Plane => Normal.G s b i z.1 z.2) volume :=
  local_cdf s b (measurable_R s b i) (int_R s b i)

def F := regular (complex_local (local_F s b))
def G (i : Fin k) := regular (complex_local (local_G s b i))
def T (i : Fin k) := weak ex (G s b i)
def S (i : Fin k) := weak ey (G s b i)
def f := weak ex (weak ey (F s b))
def M (i : Fin k) := weak ex (S s b i)

theorem F_pair (φ : Test Plane) :
    pair (F s b) φ = ∫ w, H φ (point s b w) ∂law s := by
  rw [F, regular_pair]
  simpa [cdf, Normal.F, law, setIntegral_const, Complex.real_smul, mul_comm] using
    (swap s b (integrable_const (μ := law s) (1:ℝ)) φ).1

theorem G_pair (i : Fin k) (φ : Test Plane) :
    pair (G s b i) φ = ∫ w, R s b i w • H φ (point s b w) ∂law s := by
  rw [G, regular_pair]
  simpa [cdf, Normal.G, law, Complex.real_smul, mul_comm] using
    (swap s b (int_R s b i) φ).1

private theorem vertical (φ : Test Plane) (x y : ℝ) :
    (∫ t in Ici y, (D ey φ).val (x,t)) = -φ.val (x,y) := by
  have hc : ContDiff ℝ 1 φ.val := (smooth φ).of_le (by simp)
  have hk : HasCompactSupport (fun t => φ.val (x,t)) := by
    refine HasCompactSupport.of_support_subset_isCompact ((compact φ).image continuous_snd) ?_
    exact fun t ht => ⟨(x,t), subset_tsupport φ.val ht, rfl⟩
  have hd (t : ℝ) : deriv (fun u => φ.val (x,u)) t = (D ey φ).val (x,t) :=
    ((hc.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv
  rw [← restrict_Ioi_eq_restrict_Ici]
  simp_rw [← hd]
  exact hk.integral_Ioi_deriv_eq (hc.comp (contDiff_const.prodMk contDiff_id)) y

private theorem horizontal (φ : Test Plane) (x y : ℝ) :
    (∫ t in Ici x, (D ex φ).val (t,y)) = -φ.val (x,y) := by
  have hc : ContDiff ℝ 1 φ.val := (smooth φ).of_le (by simp)
  have hk : HasCompactSupport (fun t => φ.val (t,y)) := by
    refine HasCompactSupport.of_support_subset_isCompact ((compact φ).image continuous_fst) ?_
    exact fun t ht => ⟨(t,y), subset_tsupport φ.val ht, rfl⟩
  have hd (t : ℝ) : deriv (fun u => φ.val (u,y)) t = (D ex φ).val (t,y) :=
    ((hc.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv
  rw [← restrict_Ioi_eq_restrict_Ici]
  simp_rw [← hd]
  exact hk.integral_Ioi_deriv_eq (hc.comp (contDiff_id.prodMk contDiff_const)) x

theorem H_y (φ : Test Plane) (p : Plane) :
    H (D ey φ) p = -∫ x in Ici p.1, φ.val (x,p.2) := by
  have hi : Integrable (D ey φ).val :=
    (smooth _).continuous.integrable_of_hasCompactSupport (compact _)
  rw [H, show Ici p = Ici p.1 ×ˢ Ici p.2 from rfl, Measure.volume_eq_prod,
    setIntegral_prod _ hi.integrableOn]
  simp_rw [vertical, integral_neg]

theorem H_x (φ : Test Plane) (p : Plane) :
    H (D ex φ) p = -∫ y in Ici p.2, φ.val (p.1,y) := by
  have hi : Integrable (D ex φ).val :=
    (smooth _).continuous.integrable_of_hasCompactSupport (compact _)
  rw [H, show Ici p = Ici p.1 ×ˢ Ici p.2 from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_symm]
  · simp_rw [horizontal, integral_neg]
  · rw [Measure.prod_restrict]
    exact hi.integrableOn

theorem H_xy (φ : Test Plane) (p : Plane) : H (D ey (D ex φ)) p = φ.val p := by
  rw [H_y, horizontal, neg_neg]

theorem f_pair (φ : Test Plane) :
    pair (f s b) φ = ∫ w, φ.val (point s b w) ∂law s := by
  simp only [f, weak_pair, F_pair, H_xy, neg_neg]

theorem M_pair (i : Fin k) (φ : Test Plane) :
    pair (M s b i) φ = ∫ w, R s b i w • φ.val (point s b w) ∂law s := by
  simp only [M, S, weak_pair, G_pair, H_xy, neg_neg]

private theorem pair_sum (u : Fin k → T5.Dist Plane) (φ : Test Plane) :
    pair (∑ i, u i) φ = ∑ i, pair (u i) φ := by
  let ev : T5.Dist Plane →ₗ[ℂ] ℂ :=
    { toFun := fun T => pair T φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum ev u _

private theorem sum_G (c : Fin k → ℝ) (φ : Test Plane) :
    (∑ i, (c i : ℂ) * pair (G s b i) φ) =
      ∫ w, ((∑ i, c i * R s b i w : ℝ) : ℂ) * H φ (point s b w) ∂law s := by
  have hi (i : Fin k) := ((swap s b (int_R s b i) φ).2).const_mul (c i : ℂ)
  simp_rw [G_pair, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.real_smul, mul_assoc]

theorem weight_x : Xop (weak ex (F s b)) = ∑ i, T s b i := by
  apply pair_ext
  intro φ
  rw [Xop, coord_pair, weak_pair, F_pair, pair_sum]
  simp only [T, weak_pair, Finset.sum_neg_distrib]
  have e := sum_G s b (fun _ => 1) (D ex φ)
  simp only [Complex.ofReal_one, one_mul] at e
  rw [e]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [H_x, H_x]
  change -(∫ y in Ici (Y s b w), (X s b w : ℂ) * φ.val (X s b w,y)) =
    (X s b w : ℂ) * -(∫ y in Ici (Y s b w), φ.val (X s b w,y))
  rw [integral_const_mul, mul_neg]

theorem weight_y : Yop (weak ey (F s b)) = ∑ i, (s.lam i : ℂ) • S s b i := by
  apply pair_ext
  intro φ
  rw [Yop, coord_pair, weak_pair, F_pair, pair_sum]
  have e (i : Fin k) : pair ((s.lam i : ℂ) • S s b i) φ =
      (s.lam i : ℂ) * -pair (G s b i) (D ey φ) := rfl
  simp only [e, mul_neg, Finset.sum_neg_distrib]
  rw [sum_G]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [H_y, H_y]
  change -(∫ x in Ici (X s b w), (Y s b w : ℂ) * φ.val (x,Y s b w)) =
    (Y s b w : ℂ) * -(∫ x in Ici (X s b w), φ.val (x,Y s b w))
  rw [integral_const_mul, mul_neg]

theorem T_y (i : Fin k) : weak ey (T s b i) = M s b i := weak_comm _ _ _

theorem S_x (i : Fin k) : weak ex (S s b i) = M s b i := rfl

theorem weight_xf : Xop (f s b) = ∑ i, M s b i := by
  have h := congrArg (weak ey) (weight_x s b)
  have commute := weyl ey (ContinuousLinearMap.fst ℝ ℝ ℝ) (weak ex (F s b))
  simp only [show ContinuousLinearMap.fst ℝ ℝ ℝ ey = 0 from rfl, Complex.ofReal_zero, zero_smul, sub_eq_zero]
    at commute
  unfold Xop at h ⊢
  rw [commute, weak_comm ey ex, map_sum] at h
  simpa only [T_y] using! h

theorem weight_yf : Yop (f s b) = ∑ i, (s.lam i : ℂ) • M s b i := by
  have h := congrArg (weak ex) (weight_y s b)
  have commute := weyl ex (ContinuousLinearMap.snd ℝ ℝ ℝ) (weak ey (F s b))
  simp only [show ContinuousLinearMap.snd ℝ ℝ ℝ ex = 0 from rfl, Complex.ofReal_zero, zero_smul, sub_eq_zero]
    at commute
  unfold Yop at h ⊢
  rw [commute, map_sum] at h
  simpa only [map_smul, S_x] using! h

private theorem ibp_real (i : Fin k) (a : Plane → ℝ) (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) :
    (∫ z, a z * Normal.G s b i z.1 z.2) =
      s.mult i * (∫ z, a z * Normal.F s b z.1 z.2) +
      2 * ((∫ z, Weak.D a ex z * Normal.G s b i z.1 z.2) +
        s.lam i * ∫ z, Weak.D a ey z * Normal.G s b i z.1 z.2) := by
  have hc : ContDiff ℝ 1 a := ha.of_le (by simp)
  have h := Weak.weak_moments (factorized s b) i hc hs
  let U := fun z : Plane => Normal.G s b i z.1 z.2
  let V := fun z : Plane => Normal.F s b z.1 z.2
  have hu : Integrable (fun z => a z * U z) :=
    (local_G s b i).integrable_smul_left_of_hasCompactSupport ha.continuous hs
  have hv : Integrable (fun z => a z * V z) :=
    (local_F s b).integrable_smul_left_of_hasCompactSupport ha.continuous hs
  have hd (v : Plane) : Integrable (fun z => Weak.D a v z * U z) :=
    (local_G s b i).integrable_smul_left_of_hasCompactSupport
      (Weak.D_test hc hs v).1 (Weak.D_test hc hs v).2
  change (∫ z, (U z - s.mult i * V z) * a z) =
    2 * ∫ z, U z * (Weak.D a ex z + s.lam i * Weak.D a ey z) at h
  have e (z) : (U z - s.mult i * V z) * a z =
      a z * U z - s.mult i * (a z * V z) := by ring
  have e' (z) : U z * (Weak.D a ex z + s.lam i * Weak.D a ey z) =
      Weak.D a ex z * U z + s.lam i * (Weak.D a ey z * U z) := by ring
  simp_rw [e, e'] at h
  rw [integral_sub hu (hv.const_mul _), integral_add (hd ex) ((hd ey).const_mul _),
    integral_const_mul, integral_const_mul] at h
  exact sub_eq_iff_eq_add'.mp h

theorem ibp (i : Fin k) :
    G s b i = (s.mult i : ℂ) • F s b - (2 : ℂ) • T s b i -
      (2 * (s.lam i : ℂ)) • S s b i := by
  apply real_ext
  intro a ha hs
  let φ := complexTest ha hs
  change pair (G s b i) φ = (s.mult i : ℂ) * pair (F s b) φ -
    2 * pair (T s b i) φ - 2 * (s.lam i : ℂ) * pair (S s b i) φ
  unfold φ T S G F
  rw [real_pair (local_G s b i) ha hs, real_pair (local_F s b) ha hs,
    real_weak_pair (local_G s b i) ha hs ex, real_weak_pair (local_G s b i) ha hs ey,
    ibp_real s b i a ha hs]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Weak.D]
  ring

theorem T_x (i : Fin k) :
    weak ex (T s b i) = (1 / 2 : ℂ) •
      ((s.mult i : ℂ) • weak ex (F s b) - T s b i) - (s.lam i : ℂ) • M s b i := by
  have h := congrArg (weak ex) (ibp s b i)
  simp only [map_sub, map_smul, S_x] at h
  conv_rhs => rw [T, h]
  unfold T
  module

theorem S_y (i : Fin k) :
    (s.lam i : ℂ) • weak ey (S s b i) = (1 / 2 : ℂ) •
      ((s.mult i : ℂ) • weak ey (F s b) - S s b i) - M s b i := by
  have h := congrArg (weak ey) (ibp s b i)
  simp only [map_sub, map_smul, T_y] at h
  conv_rhs => rw [S, h]
  unfold S
  module

theorem transport (i : Fin k) :
    weak ex (M s b i) + (s.lam i : ℂ) • weak ey (M s b i) =
      ((s.mult i : ℂ) / 2) • f s b - (1 / 2 : ℂ) • M s b i := by
  have h := congrArg (weak ey) (T_x s b i)
  rw [weak_comm ey ex, T_y, map_sub, map_smul, map_sub, map_smul, weak_comm ey ex,
    T_y, map_smul] at h
  rw [h]
  unfold f
  module

end HGM.T5.Weights
