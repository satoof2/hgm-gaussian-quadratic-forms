module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import HGM.Scaling
public import Mathlib.Analysis.Calculus.Monotone
public import HGM.Weights
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
set_option maxHeartbeats 1000000


/-! Interior regularity without assuming continuity of the Radon–Nikodym
density. First obtain ∂ₓG from the angular primitive and the oblique derivative
from weak integration by parts. Differentiating the latter in x recovers an
ODE for the primitive off the eigenvalues. This selects a classical version
of the mixed derivative and permits the differentiation in L1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter HGM.Weak
open scoped Topology
namespace HGM.Normal

variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))
  {x y : ℝ}

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))

private lemma no_boundary (x y : ℝ) :
    ∀ᵐ v ∂standard (Index s), X s b v ≠ x ∧ Y s b v ≠ y := by
  let i : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) s.two_le⟩
  let A := residual s b i
  have ha : Measurable A := Finset.measurable_sum _ fun j _ =>
    (measurable_R s b j).smul measurable_const
  have hr := measurable_R s b i
  let f := fun q : Plane × ℝ => q.1 + q.2 • ((1,s.lam i) : Plane)
  have hf : Measurable f := by unfold f; fun_prop
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hr.aemeasurable).mp
    (residual_indep s b i)
  have h : ∀ᵐ q ∂(standard (Index s)).map (fun v => (A v,R s b i v)),
      (f q).1 ≠ x ∧ (f q).2 ≠ y := by
    rw [hmap, R_law]
    let := chi_prob (s.mult_pos i)
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun hf.fst measurable_const).compl.inter
      (measurableSet_eq_fun hf.snd measurable_const).compl)).mpr
    refine ae_of_all _ fun a => (withDensity_absolutelyContinuous _ _).ae_le ?_
    have avoid (t : ℝ) : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff]
    filter_upwards [avoid (x-a.1), avoid ((y-a.2)/s.lam i)] with r hx hy
    change (f (a,r)).1 ≠ x ∧ (f (a,r)).2 ≠ y
    simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
    exact ⟨fun he => hx (by linarith), fun he => hy ((eq_div_iff (s.lam_ne_zero i)).mpr
      (by linarith))⟩
  have h' := (ae_map_iff (ha.prodMk hr).aemeasurable
    ((measurableSet_eq_fun hf.fst (measurable_const (a := x))).compl.inter
    (measurableSet_eq_fun hf.snd (measurable_const (a := y))).compl)).mp h
  filter_upwards [h'] with v hv
  change (residual s b i v + R s b i v • ((1,s.lam i) : Plane)).1 ≠ x ∧
    (residual s b i v + R s b i v • ((1,s.lam i) : Plane)).2 ≠ y at hv
  rwa [residual_add] at hv

/-- Both threshold surfaces together have zero Gaussian measure. -/
theorem threshold_null (x y : ℝ) :
    standard (Index s) ({v | X s b v = x} ∪ {v | Y s b v = y}) = 0 := by
  apply measure_mono_null _ (ae_iff.mp (no_boundary s b x y))
  rintro v (h|h) hv
  · exact hv.1 h
  · exact hv.2 h

theorem heaviside_ae (x y : ℝ) (H K : ℝ → ℝ) (h : ∀ t, t ≠ 0 → H t = K t) :
    (fun v => H (x - X s b v) * H (y - Y s b v)) =ᵐ[standard (Index s)]
      fun v => K (x - X s b v) * K (y - Y s b v) := by
  filter_upwards [no_boundary s b x y] with v hv
  exact congrArg₂ (· * ·) (h _ (sub_ne_zero.mpr hv.1.symm)) (h _ (sub_ne_zero.mpr hv.2.symm))

private lemma cdf_cont {u : Space s → ℝ} (hu : Measurable u)
    (hb : ∀ v, ‖u v‖ ≤ 1 + X s b v) :
    Continuous (fun p : Plane => ∫ v in event s b p.1 p.2, u v ∂standard (Index s)) := by
  rw [continuous_iff_continuousAt]
  intro p
  simp_rw [← integral_indicator (measurable_event s b _ _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 + |p.1|)
    (Eventually.of_forall fun q => (hu.indicator (measurable_event s b _ _)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [continuous_fst.continuousAt.eventually
      (gt_mem_nhds (show p.1 < p.1 + 1 by linarith))] with q hq
    refine ae_of_all _ fun v => ?_
    by_cases hv : v ∈ event s b q.1 q.2
    · rw [indicator_of_mem hv]
      change q.1 < p.1 + 1 at hq
      linarith [hb v, hv.1, le_abs_self p.1]
    · rw [indicator_of_notMem hv, norm_zero]; positivity
  · filter_upwards [no_boundary s b p.1 p.2] with v hv
    apply tendsto_const_nhds.congr'
    have aux {a : ℝ} {f : Plane → ℝ} (hc : Continuous f) (hn : a ≠ f p) :
        ∀ᶠ q in 𝓝 p, a ≤ f q ↔ a ≤ f p := by
      rcases lt_or_gt_of_ne hn with h|h
      · exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hq => iff_of_true hq.le h.le
      · exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hq =>
          iff_of_false (not_le.mpr hq) (not_le.mpr h)
    filter_upwards [aux continuous_fst hv.1, aux continuous_snd hv.2] with q h₁ h₂
    simp [indicator, event, h₁, h₂]
    congr 1

theorem continuous_F : Continuous (fun p : Plane => F s b p.1 p.2) := by
  have h := cdf_cont s b (measurable_const (a := (1:ℝ))) (by
    intro v; simp [X_eq])
  simpa [F, setIntegral_const] using! h

theorem continuous_G (i : Fin k) : Continuous (fun p : Plane => G s b i p.1 p.2) := by
  refine cdf_cont s b (measurable_R s b i) fun v => ?_
  have hn (j) : 0 ≤ R s b j v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (hn i)]
  exact (Finset.single_le_sum (f := fun j => R s b j v) (fun j _ => hn j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left one_pos.le)

private lemma prim {f : ℝ → ℝ} (hi : Integrable f) (t : ℝ) :
    (∫ a in Iic t, f a) = (∫ a in Iic 0, f a) + ∫ a in (0:ℝ)..t, f a := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  ring

def cumulative (i : Fin k) (t : ℝ) := ∫ a in Iic t, g s i a

theorem cumulative_cont (i : Fin k) : Continuous (cumulative s i) := by
  unfold cumulative
  rw [show (fun t => ∫ a in Iic t, g s i a) = _ from funext (prim (integrable_g s i))]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => (integrable_g s i).intervalIntegrable) _)

private def q (s : Spectrum k) (x : ℝ) := x * ChiSq.density s.n x

private lemma q_deriv (hx : 0 < x) :
    HasDerivAt (q s) (((s.n:ℝ)-x) * ChiSq.density s.n x / 2) x := by
  simpa only [q, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using!
    (ChiSq.hasDerivAt_twice_weighted (m := s.n) hx).div_const 2

private def T (i : Fin k) (x y : ℝ) := q s x * cumulative s i (y/x)

private lemma T_cont (i : Fin k) (hx : 0 < x) (y : ℝ) :
    ContinuousAt (fun p : Plane => T s i p.1 p.2) (x,y) :=
  by
    have h₁ : ContinuousAt (fun p : Plane => p.1) (x,y) := continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun p : Plane => p.2) (x,y) := continuous_snd.continuousAt
    exact ((q_deriv s hx).continuousAt.comp (f := Prod.fst) (x := (x,y)) h₁).mul
      ((cumulative_cont s i).continuousAt.comp (h₂.div h₁ hx.ne'))

private lemma Gx (i : Fin k) (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun a => G s b i a y) (T s i x y) x := by
  let f := fun a => ∫ t in Iic y, M s i (a,t)
  have hi : Integrable f := by
    have h := ((integrable_M s i).integrableOn (s := univ ×ˢ Iic y))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h.integral_prod_left
  have he (a : ℝ) : G s b i a y = (∫ t in Iic 0, f t) + ∫ t in (0:ℝ)..a, f t := by
    rw [← prim hi, G_cdf s b i (a,y), show Iic (a,y) = Iic a ×ˢ Iic y from rfl,
      Measure.volume_eq_prod, setIntegral_prod _ (integrable_M s i).integrableOn]
  have ht : f =ᶠ[𝓝 x] fun a => T s i a y := by
    filter_upwards [lt_mem_nhds hx] with a ha
    simp only [f, T, q, cumulative, M]
    rw [integral_const_mul, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Iic]
    have e (t : ℝ) : (Iic y).indicator (fun u => g s i (u/a)) t =
        (Iic (y/a)).indicator (g s i) (t/a) := by simp [indicator, div_le_div_iff_of_pos_right ha]
    simp_rw [e]
    rw [Measure.integral_comp_div, smul_eq_mul, abs_of_pos ha]
    ring
  have hc : ContinuousAt f x := (show ContinuousAt (fun a => T s i a y) x from
    (T_cont s i hx y).comp (f := fun a => (a,y)) (x := x) (continuous_id'.prodMk continuous_const).continuousAt).congr ht.symm
  simp_rw [he]
  rw [← show f x = T s i x y from ht.eq_of_nhds]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _

/-! Continuous weak directional derivatives give classical derivatives on every
parallel line. The mollified derivatives converge jointly in radius and base point. -/
private abbrev L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)

set_option maxHeartbeats 600000 in
private lemma line_of_weak {U V : Plane → ℝ} (hu : Continuous U) (hv : Continuous V)
    (v p : Plane) (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ q, V q * φ q) = -(∫ q, U q * D φ v q)) :
    HasDerivAt (fun t : ℝ => U (p + t • v)) (V p) 0 := by
  let B : ℕ → ContDiffBump (0 : Plane) := fun n =>
    ⟨(1 / ((n:ℝ)+1))/2, 1 / ((n:ℝ)+1), by positivity, by
      have : 0 < 1 / ((n:ℝ)+1) := by positivity
      linarith⟩
  have hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let l := fun t : ℝ => p + t • v
  have hl : Continuous l := by unfold l; fun_prop
  let J := fun (u : Plane → ℝ) (n : ℕ) (t : ℝ) => convolution ((B n).normed volume) u L volume (l t)
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (J U n) (J V n t) t := by
    let φ := (B n).normed (volume : Measure Plane)
    have hc : ContDiff ℝ 1 φ := (B n).contDiff_normed (n := 1)
    have hs : HasCompactSupport φ := (B n).hasCompactSupport_normed
    have hline : HasDerivAt l v t := by
      simpa [l] using! ((hasDerivAt_id' t).smul_const v).const_add p
    have h := (hs.hasFDerivAt_convolution_right (μ := volume) L.flip hu.locallyIntegrable hc
      (l t)).comp_hasDerivAt t hline
    rw [convolution_precompR_apply (μ := volume) L.flip hu.locallyIntegrable (hs.fderiv ℝ)
      (hc.continuous_fderiv (by norm_num)), convolution_flip, convolution_flip] at h
    suffices he : J V n t = convolution (fun a => fderiv ℝ φ a v) U L volume (l t) by
      rw [he]
      exact h
    let ψ := fun q => φ (l t - q)
    have he (q : Plane) : D ψ v q = -D φ v (l t - q) := by
      have hd := (hc.differentiable (by norm_num) (l t - q)).hasFDerivAt.comp q
        ((hasFDerivAt_const (l t) q (𝕜 := ℝ)).sub (hasFDerivAt_id q))
      unfold D ψ
      rw [show (fun q => φ (l t - q)) = φ ∘ (fun q => l t - q) from rfl, hd.fderiv]
      simp
    have hw' := hw ψ (hc.comp (contDiff_const.sub contDiff_id))
      (hs.comp_homeomorph (Homeomorph.subLeft (l t)))
    unfold J
    rw [convolution_eq_swap, convolution_eq_swap]
    simp_rw [he, mul_neg, integral_neg, neg_neg] at hw'
    change (∫ q, ψ q * V q) = ∫ q, D φ v (l t - q) * U q
    simp_rw [mul_comm (ψ _) _, mul_comm (D φ v _) _]
    exact hw'
  have hlim : TendstoUniformlyOnFilter (J V) (fun t => V (l t)) atTop (𝓝 0) := by
    rw [tendstoUniformlyOnFilter_iff_tendsto]
    have ht : Tendsto (fun z : ℕ × ℝ => J V z.1 z.2) (atTop ×ˢ 𝓝 0) (𝓝 (V (l 0))) :=
      ContDiffBump.convolution_tendsto_right (φ := fun z : ℕ × ℝ => B z.1)
        (g := fun _ => V) (k := fun z => l z.2) (hB.comp tendsto_fst)
        (Eventually.of_forall fun _ => hv.aestronglyMeasurable)
        ((hv.tendsto _).comp tendsto_snd) ((hl.tendsto _).comp tendsto_snd)
    exact (((hv.comp hl).tendsto 0 |>.comp tendsto_snd).prodMk_nhds ht).mono_right
      (nhds_le_uniformity _)
  have h := hasDerivAt_of_tendstoUniformlyOnFilter (f := J U) (g := fun t => U (l t))
    hlim (Eventually.of_forall fun z => hd z.1 z.2)
    (Eventually.of_forall fun t => ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) hB hu (l t))
  simpa [l] using! h

private def A (i : Fin k) (x y : ℝ) := (s.mult i * F s b x y - G s b i x y) / 2

private lemma G_line (i : Fin k) (x y t : ℝ) :
    HasDerivAt (fun r => G s b i (x+r) (y+s.lam i*r)) (A s b i (x+t) (y+s.lam i*t)) t := by
  have h : Continuous (fun p : Plane => A s b i p.1 p.2) :=
    ((continuous_const.mul (continuous_F s b)).sub (continuous_G s b i)).div_const _
  have hline := line_of_weak (continuous_G s b i) h ((1,s.lam i) : Plane)
    (x+t,y+s.lam i*t)
  have hd := hline (by
    intro φ hc hs
    have hw := weak_moments (factorized s b) i hc hs
    have he (p : Plane) : D φ (1,s.lam i) p = D φ (1,0) p + s.lam i * D φ (0,1) p := by
      unfold D
      rw [show ((1,s.lam i) : Plane) = (1,0) + s.lam i • ((0,1) : Plane) by ext <;> simp,
        map_add, map_smul, smul_eq_mul]
    simp_rw [he]
    simp only [moments] at hw
    have e (p : Plane) : A s b i p.1 p.2 * φ p =
        -((G s b i p.1 p.2 - s.mult i * F s b p.1 p.2) * φ p) / 2 := by unfold A; ring
    simp_rw [e, integral_div, integral_neg, hw]
    ring)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  convert! hd using 2
  simp [add_mul, add_assoc, mul_comm]

/-- Recover the derivative of an unweighted CDF from its first moment.
The two tangent bounds also work for negative increments. -/
private lemma reverse_threshold {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω → ℝ} {E : ℝ → Set Ω} {B : Set Ω}
    {H : ℝ → ℝ} {a d : ℝ} (ha : a ≠ 0)
    (he : ∀ t w, w ∈ E t ↔ U w ≤ t ∧ w ∈ B)
    (hm : ∀ t, MeasurableSet (E t)) (hi : ∀ t, IntegrableOn U (E t) μ)
    (eq : ∀ t, H t = ∫ w in E t, U w ∂μ)
    (hc : ContinuousAt (fun t => μ.real (E t)) a) (hd : HasDerivAt H d a) :
    HasDerivAt (fun t => μ.real (E t)) (d / a) a := by
  let P := fun t => μ.real (E t)
  let J := fun t => t * P t - H t
  have lower (t u : ℝ) : t * P u - H u ≤ J t := by
    have rep (v) : t * P v - H v = ∫ w, (E v).indicator (fun w => t - U w) w ∂μ := by
      rw [integral_indicator (hm v), integral_sub (integrable_const _) (hi v),
        setIntegral_const, eq, smul_eq_mul, mul_comm t]
    have it (v) := (integrable_indicator_iff (hm v)).mpr
      ((integrable_const t).sub (hi v))
    unfold J
    rw [rep, rep]
    apply integral_mono (it u) (it t)
    intro w
    by_cases hu : w ∈ E u <;> by_cases ht : w ∈ E t <;> simp [hu,ht]
    · exact le_of_not_ge fun h => ht ((he t w).mpr ⟨h,((he u w).mp hu).2⟩)
    · exact ((he t w).mp ht).1
  have hj : HasDerivAt J (P a) a := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hp : Tendsto P (𝓝[≠] a) (𝓝 (P a)) := hc.mono_left nhdsWithin_le_nhds
    have hmin := (tendsto_const_nhds (x := P a) (f := 𝓝[≠] a)).min hp
    have hmax := (tendsto_const_nhds (x := P a) (f := 𝓝[≠] a)).max hp
    rw [min_self] at hmin
    rw [max_self] at hmax
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    all_goals
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h₁ : (t-a)*P a ≤ J t - J a := by unfold J; linarith [show t * P a - H a ≤ t * P t - H t from lower t a]
      have h₂ : J t - J a ≤ (t-a)*P t := by unfold J; linarith [show a * P t - H t ≤ a * P a - H a from lower a t]
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (show t ≠ a from ht) with h|h
    · exact (min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith))
    · exact (min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))
    · exact ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)).trans (le_max_left _ _)
    · exact ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)).trans (le_max_right _ _)
  have h := (hj.add hd).div (hasDerivAt_id' a) ha
  have e : ((P a + d) * a - (J a + H a) * 1) / a^2 = d/a := by
    unfold J; field_simp; ring
  simp only [Pi.add_apply,e] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ha] with t ht
  simp [J, P, mul_div_cancel_left₀ _ ht]

private lemma R_int (x y : ℝ) (i : Fin k) : IntegrableOn (R s b i) (event s b x y)
    (standard (Index s)) := by
  apply Measure.integrableOn_of_bounded (measure_ne_top _ _)
    (measurable_R s b i).aestronglyMeasurable (M := x)
  filter_upwards [ae_restrict_mem (measurable_event s b x y)] with w hw
  have nn (j : Fin k) : 0 ≤ R s b j w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (nn i)]
  exact (Finset.single_le_sum (f := fun j => R s b j w) (fun j _ => nn j)
    (Finset.mem_univ i)).trans hw.1

private def Fx (x y : ℝ) := (∑ i, T s i x y) / x

private lemma F_x (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t => F s b t y) (Fx s x y) x := by
  refine reverse_threshold (μ := standard (Index s)) (U := X s b)
    (E := fun t => event s b t y) (B := {w | Y s b w ≤ y})
    (H := fun t => ∑ i, G s b i t y) hx.ne' (fun _ _ => Iff.rfl)
    (fun t => measurable_event s b t y) ?_ ?_ ?_ (HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => Gx s b i hx y)
  · intro t; exact integrable_finsetSum _ fun i _ => R_int s b t y i
  · intro t; exact (integral_finsetSum _ fun i _ => R_int s b t y i).symm
  · exact ((continuous_F s b).comp (continuous_id'.prodMk (continuous_const (y := y)))).continuousAt

/-- A secant in the first coordinate, with both endpoints allowed to move. -/
private lemma secant {U V : Field2} (hx : 0 < x)
    (hd : ∀ a c, 0 < a → HasDerivAt (fun u => U u c) (V a c) a)
    (hc : ContinuousAt (fun p : Plane => V p.1 p.2) (x,y))
    {ι : Type} {l : Filter ι} {a b c : ι → ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x)) (hc' : Tendsto c l (𝓝 y))
    (hn : ∀ᶠ i in l, a i ≠ b i) :
    Tendsto (fun i => (U (b i) (c i) - U (a i) (c i)) / (b i - a i)) l (𝓝 (V x y)) := by
  intro S hS
  obtain ⟨u,hu,v,hv,hsub⟩ := mem_nhds_prod_iff.mp (hc hS)
  obtain ⟨r,t,hrt,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu (lt_mem_nhds hx))
  rw [Filter.mem_map]
  filter_upwards [ha (Ioo_mem_nhds hrt.1 hrt.2), hb (Ioo_mem_nhds hrt.1 hrt.2),
    hc' hv, hn] with i hi hj hk he
  change a i ∈ Ioo r t at hi
  change b i ∈ Ioo r t at hj
  have aux (m n : ℝ) (hm : m ∈ Ioo r t) (hn : n ∈ Ioo r t) (hlt : m < n) :
      (U n (c i) - U m (c i)) / (n-m) ∈ S := by
    have H (z) (hz : z ∈ Icc m n) := hI (show z ∈ Ioo r t from
      ⟨hm.1.trans_le hz.1,hz.2.trans_lt hn.2⟩)
    obtain ⟨z,hz,hdz⟩ := exists_hasDerivAt_eq_slope (fun z => U z (c i))
      (fun z => V z (c i)) hlt (fun z hz => (hd z _ (H z hz).2).continuousAt.continuousWithinAt)
      (fun z hz => hd z _ (H z (Ioo_subset_Icc_self hz)).2)
    rw [← hdz]
    exact hsub (show (z,c i) ∈ u ×ˢ v from ⟨(H z (Ioo_subset_Icc_self hz)).1,hk⟩)
  rcases lt_or_gt_of_ne he with h|h
  · exact aux _ _ hi hj h
  · change (U (b i) (c i) - U (a i) (c i)) / (b i - a i) ∈ S
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact aux _ _ hj hi h

private def S (i : Fin k) (x y : ℝ) := (A s b i x y - T s i x y) / s.lam i

private lemma Gy (i : Fin k) (hx : 0 < x) (y : ℝ) :
    HasDerivAt (G s b i x) (S s b i x y) y := by
  have hg := (G_line s b i x y 0)
  simp only [add_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero, zero_add, smul_eq_mul,
    ← div_eq_inv_mul] at hg
  have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := secant (U := G s b i) hx (fun a c h => Gx s b i h c) (T_cont s i hx y)
    (l := 𝓝[≠] (0:ℝ)) tendsto_const_nhds
    (b := fun r => x+r) (by simpa using! hid.const_add x)
    (c := fun r => y+s.lam i*r) (by simpa using! (hid.const_mul (s.lam i)).const_add y)
    (by filter_upwards [self_mem_nhdsWithin] with r hr; simp [show r ≠ 0 from hr])
  have hd : HasDerivAt (fun t => G s b i x (y+s.lam i*t)) (A s b i x y - T s i x y) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, mul_zero, add_zero, smul_eq_mul, ← div_eq_inv_mul]
    simpa only [add_sub_cancel_left, ← sub_div, sub_sub_sub_cancel_left] using! hg.sub ht
  have h := hd.comp_of_eq y (((hasDerivAt_id' y).sub_const y).div_const (s.lam i))
    (by simp)
  simp only [Function.comp_def, mul_div_cancel₀ _ (s.lam_ne_zero i), add_sub_cancel] at h
  simpa [S, div_eq_mul_inv] using! h

private def Ax (i : Fin k) (x y : ℝ) := (s.mult i * Fx s x y - T s i x y) / 2

include b in
private lemma T_line (i : Fin k) (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t => T s i (x+t) (y+s.lam i*t)) (Ax s i x y) 0 := by
  have ha (a c : ℝ) (h : 0 < a) : HasDerivAt (fun u => A s b i u c) (Ax s i a c) a :=
    (((F_x s b h c).const_mul (s.mult i:ℝ)).sub (Gx s b i h c)).div_const 2
  have hfc : ContinuousAt (fun p : Plane => Fx s p.1 p.2) (x,y) :=
    (show ContinuousAt (fun p : Plane => ∑ j, T s j p.1 p.2) (x,y) from
      tendsto_finsetSum _ (fun j _ => (T_cont s j hx y).tendsto)).div
      continuous_fst.continuousAt hx.ne'
  have hc : ContinuousAt (fun p : Plane => Ax s i p.1 p.2) (x,y) :=
    ((continuousAt_const.mul hfc).sub (T_cont s i hx y)).div_const 2
  let f := fun (r t : ℝ) =>
    (G s b i (x+t+r) (y+s.lam i*t) - G s b i (x+t) (y+s.lam i*t))/r
  let d := fun (r t : ℝ) =>
    (A s b i (x+t+r) (y+s.lam i*t) - A s b i (x+t) (y+s.lam i*t))/r
  let V := fun t => Ax s i (x+t) (y+s.lam i*t)
  let l := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝 (0:ℝ))
  have hr : Tendsto (fun p : Plane => p.1) l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun p : Plane => p.2) l (𝓝 0) := tendsto_snd
  have hu : Tendsto (fun p : Plane => x+p.2) l (𝓝 x) := by simpa using! ht.const_add x
  have hv : Tendsto (fun p : Plane => y+s.lam i*p.2) l (𝓝 y) := by
    simpa using! (ht.const_mul (s.lam i)).const_add y
  have hlim : TendstoUniformlyOnFilter d V (𝓝[≠] 0) (𝓝 0) := by
    rw [tendstoUniformlyOnFilter_iff_tendsto]
    have h₁ := hc.tendsto.comp (hu.prodMk_nhds hv)
    have h₂ : Tendsto (fun p : Plane => d p.1 p.2) l (𝓝 (Ax s i x y)) := by
      have h := secant hx ha hc hu (b := fun p => x+p.2+p.1) (by simpa using! hu.add hr) hv
        (by
          filter_upwards [show ∀ᶠ p : Plane in l, p.1 ≠ 0 from
            tendsto_fst.eventually self_mem_nhdsWithin] with p hp
          exact fun he => hp (by linarith))
      simpa only [d, add_sub_cancel_left] using! h
    exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)
  have h := hasDerivAt_of_tendstoUniformlyOnFilter (f := f)
    (g := fun t => T s i (x+t) (y+s.lam i*t)) hlim
    (Eventually.of_forall fun p => by
      simpa only [f,d,add_right_comm x p.1] using!
        ((G_line s b i (x+p.1) y p.2).sub (G_line s b i x y p.2)).div_const p.1)
    (by
      have ht' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < x+t := by
        exact (continuous_const.add continuous_id').continuousAt.eventually
          (lt_mem_nhds (by simpa using! hx : 0 < x + 0))
      filter_upwards [ht'] with t ht''
      simpa only [f, smul_eq_mul, ← div_eq_inv_mul] using
        hasDerivAt_iff_tendsto_slope_zero.mp (Gx s b i ht'' (y+s.lam i*t)))
  simpa only [V, add_zero, mul_zero] using! h

private def Fy (x y : ℝ) := (∑ i, s.lam i * S s b i x y) / y

private lemma F_y (hx : 0 < x) (hy : y ≠ 0) :
    HasDerivAt (F s b x) (Fy s b x y) y := by
  have hi (t) (i) := (R_int s b x t i).const_mul (s.lam i)
  refine reverse_threshold (μ := standard (Index s)) (U := Y s b)
    (E := event s b x) (B := {w | X s b w ≤ x})
    (H := fun t => ∑ i, s.lam i * G s b i x t) hy (fun _ _ => and_comm)
    (measurable_event s b x) ?_ ?_ ?_ (HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (Gy s b i hx y).const_mul (s.lam i))
  · intro t; exact integrable_finsetSum _ fun i _ => hi t i
  · intro t
    unfold Y G
    rw [integral_finsetSum _ (fun i _ => hi t i)]
    simp_rw [integral_const_mul]
  · exact ((continuous_F s b).comp ((continuous_const (y := x)).prodMk continuous_id')).continuousAt

/-- Joint continuity, including points on the eigenvalue rays. -/
theorem quadrant_partials :
    let U := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
    ContinuousOn (fun p : Plane => dx (F s b) p.1 p.2) U ∧
    ContinuousOn (fun p : Plane => dy (F s b) p.1 p.2) U ∧
    ∀ i, ContinuousOn (fun p : Plane => dx (G s b i) p.1 p.2) U ∧
      ContinuousOn (fun p : Plane => dy (G s b i) p.1 p.2) U := by
  let U := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have ht (i) : ContinuousOn (fun p : Plane => T s i p.1 p.2) U :=
    fun p hp => (T_cont s i hp.1 p.2).continuousWithinAt
  have hs (i) : ContinuousOn (fun p : Plane => S s b i p.1 p.2) U := by
    have h : Continuous (fun p : Plane => A s b i p.1 p.2) :=
      ((continuous_const.mul (continuous_F s b)).sub (continuous_G s b i)).div_const _
    exact (h.continuousOn.sub (ht i)).div_const _
  refine ⟨?_, ?_, fun i => ⟨(ht i).congr fun p hp => (Gx s b i hp.1 p.2).deriv,
    (hs i).congr fun p hp => (Gy s b i hp.1 p.2).deriv⟩⟩
  · exact ((continuousOn_finsetSum Finset.univ fun i _ => ht i).div
      continuous_fst.continuousOn (fun _ hp => ne_of_gt hp.1)).congr
      fun p hp => (F_x s b hp.1 p.2).deriv
  · exact ((continuousOn_finsetSum Finset.univ fun i _ =>
      (continuousOn_const (c := s.lam i)).mul (hs i)).div
      continuous_snd.continuousOn (fun _ hp => ne_of_gt hp.2)).congr
      fun p hp => (F_y s b hp.1 (ne_of_gt hp.2)).deriv

private lemma q_pos (hx : 0 < x) : 0 < q s x := by
  have hn : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  exact mul_pos hx (gammaPDFReal_pos (by positivity) (by norm_num) hx)

include b in
/-- Along (1,λᵢ) through (1,t), the slope (t+λᵢr)/(1+r) has a local inverse
r=(u-t)/(λᵢ-u). This recovers a derivative of the cumulative angular mass
without differentiating its measurable density. -/
theorem cumulative_diff (i : Fin k) {t : ℝ} (ht : s.lam i - t ≠ 0) :
    DifferentiableAt ℝ (cumulative s i) t := by
  let r := fun u => (u-t)/(s.lam i-u)
  have hr : DifferentiableAt ℝ r t :=
    (differentiableAt_id.sub_const t).div (differentiableAt_const _ |>.sub differentiableAt_id) ht
  have hr0 : r t = 0 := by simp [r]
  have h1 : DifferentiableAt ℝ (fun a => T s i (1+a) (t+s.lam i*a)) (r t) := by
    rw [hr0]; exact (T_line s b i one_pos t).differentiableAt
  have h2 : DifferentiableAt ℝ (q s) (1+r t) :=
    (q_deriv s (by simp [hr0])).differentiableAt
  have hq : DifferentiableAt ℝ (fun u => q s (1+r u)) t :=
    h2.comp t (f := fun u => 1+r u) (g := q s) (hr.const_add 1)
  have h := (h1.comp t hr).div hq
    (show q s (1+r t) ≠ 0 from (q_pos s (by simp [hr0])).ne')
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(hr.continuousAt.const_add 1).eventually
    (lt_mem_nhds (show 0 < 1+r t by simp [hr0])),
    eventually_ne_nhds (sub_ne_zero.mp ht).symm] with u hu hne
  change 0 < 1+r u at hu
  have e : (t+s.lam i*r u)/(1+r u) = u := by
    apply (div_eq_iff hu.ne').mpr
    have hne' : s.lam i - u ≠ 0 := sub_ne_zero.mpr hne.symm
    unfold r
    field_simp
    ring
  simp only [Pi.div_apply,Function.comp_apply, T, e, mul_div_cancel_left₀ _ (q_pos s hu).ne']

private def qd (x : ℝ) := ((s.n:ℝ)-x) * ChiSq.density s.n x / 2

include b in
private lemma angular_eq (i : Fin k) (hx : 0 < x) (hy : s.lam i - y/x ≠ 0) :
    Ax s i x y = qd s x * cumulative s i (y/x) +
      (s.lam i - y/x) * (ChiSq.density s.n x * deriv (cumulative s i) (y/x)) := by
  have h := T_line s b i hx y

  have h₁ := (hasDerivAt_id' (0:ℝ)).const_add x
  have h₂ := ((hasDerivAt_id' (0:ℝ)).const_mul (s.lam i)).const_add y
  have hz := h₂.fun_div h₁ (by simpa using! hx.ne')
  have hc := (cumulative_diff s b i hy).hasDerivAt.comp_of_eq 0 hz (by simp)
  have hq := (q_deriv s hx).comp_of_eq 0 h₁ (by simp)
  refine (h.unique (hq.mul hc)).trans ?_
  simp only [Function.comp_apply, qd, q, mul_one, mul_zero, add_zero]
  field_simp


include b in
theorem cumulative_twice {t : ℝ} (ht : ∀ j, s.lam j - t ≠ 0) (i : Fin k) :
    DifferentiableAt ℝ (deriv (cumulative s i)) t := by
  have hq : ChiSq.density s.n 1 ≠ 0 := by simpa [q] using! (q_pos s one_pos).ne'
  have hd (j) : DifferentiableAt ℝ (fun u => T s j 1 u) t := by
    simpa [T] using! (cumulative_diff s b j (ht j)).const_mul (q s 1)
  have ha : DifferentiableAt ℝ (fun u => Ax s i 1 u) t := by
    unfold Ax Fx
    exact ((differentiableAt_const _ |>.mul
      ((DifferentiableAt.fun_sum (u := Finset.univ) (A := fun j u => T s j 1 u) (fun j _ => hd j)).div_const 1)).sub (hd i)).div_const 2
  have hd' := (ha.sub ((cumulative_diff s b i (ht i)).const_mul (qd s 1))).div
    (((differentiableAt_const _).sub (differentiableAt_id (𝕜 := ℝ))).mul_const (ChiSq.density s.n 1))
    (mul_ne_zero (ht i) hq)
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds (sub_ne_zero.mp (ht i)).symm] with u hu
  have hne : s.lam i - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have h := angular_eq s b i one_pos (y := u) (by simpa using! hne)
  simp only [div_one] at h
  simp only [Pi.div_apply,Pi.sub_apply]
  rw [h, add_sub_cancel_left, ← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero hne hq)]

/-- The classical representative selected by the primitive of the angular density. -/
def smoothM (i : Fin k) (x y : ℝ) := ChiSq.density s.n x * deriv (cumulative s i) (y/x)

private def Tx (i : Fin k) (x y : ℝ) :=
  qd s x * cumulative s i (y/x) - (y/x) * smoothM s i x y

variable {s} {gap : Gap k} (p : (x,y) ∈ region s gap)
section
include p b

private lemma T_x' (i : Fin k) :
    HasDerivAt (fun t => T s i t y) (Tx s i x y) x := by
  have h := (cumulative_diff s b i (lam_sub_z_ne_zero p i)).hasDerivAt
  have hz := (hasDerivAt_const x y).fun_div (hasDerivAt_id' x) (x_ne_zero p)
  convert! (q_deriv s p.1).mul (h.comp x hz) using 1
  simp only [Function.comp_apply]
  unfold Tx qd q smoothM z
  have hx := x_ne_zero p
  field_simp
  ring

private lemma T_y' (i : Fin k) :
    HasDerivAt (T s i x) (smoothM s i x y) y := by
  have h := (cumulative_diff s b i (lam_sub_z_ne_zero p i)).hasDerivAt
  have hz := (hasDerivAt_id' y).div_const x
  convert! (h.comp y hz).const_mul (q s x) using 1
  unfold q smoothM z
  have hx := x_ne_zero p
  field_simp


private lemma S_x' (i : Fin k) :
    HasDerivAt (fun t => S s b i t y) (smoothM s i x y) x := by
  have ha : HasDerivAt (fun t => A s b i t y) (Ax s i x y) x :=
    (((F_x s b p.1 y).const_mul (s.mult i:ℝ)).sub (Gx s b i p.1 y)).div_const 2
  convert! (ha.sub (T_x' b p i)).div_const (s.lam i) using 1
  rw [angular_eq s b i p.1 (lam_sub_z_ne_zero p i), eq_div_iff (s.lam_ne_zero i)]
  unfold Tx smoothM
  ring

private lemma S_y' (i : Fin k) : DifferentiableAt ℝ (S s b i x) y :=
  (((((F_y s b p.1 (y_ne_zero p)).const_mul (s.mult i:ℝ)).sub
    (Gy s b i p.1 y)).div_const 2).sub (T_y' b p i)).div_const (s.lam i) |>.differentiableAt

omit b in
private lemma ev_x : ∀ᶠ a in 𝓝 x, (a,y) ∈ region s gap :=
  (continuous_id'.prodMk continuous_const).continuousAt.eventually
    ((region_open s gap).eventually_mem p)

omit b in
private lemma ev_y : ∀ᶠ a in 𝓝 y, (x,a) ∈ region s gap :=
  (continuous_const.prodMk continuous_id').continuousAt.eventually
    ((region_open s gap).eventually_mem p)

omit p in
theorem T_factor (i : Fin k) (hx : 0 < x) (y : ℝ) :
    (moments s b).T i x y = x * ChiSq.density s.n x * cumulative s i (y/x) :=
  (Gx s b i hx y).deriv


private lemma T_eq (i : Fin k) : (moments s b).T i x y = T s i x y :=
  (Gx s b i p.1 y).deriv

private lemma S_eq (i : Fin k) : (moments s b).S i x y = S s b i x y :=
  (Gy s b i p.1 y).deriv

theorem M_eq (i : Fin k) : (moments s b).M i x y = smoothM s i x y :=
  ((T_y' b p i).congr_of_eventuallyEq (show (moments s b).T i x =ᶠ[𝓝 y] T s i x from
    (ev_y p).mono fun _ h => T_eq b h i)).deriv

private lemma Tx_eq (i : Fin k) : dx ((moments s b).T i) x y = Tx s i x y :=
  ((T_x' b p i).congr_of_eventuallyEq (show (fun t => (moments s b).T i t y) =ᶠ[𝓝 x]
    (fun t => T s i t y) from (ev_x p).mono fun _ h => T_eq b h i)).deriv

theorem ibp : IBP s (moments s b) x y := by
  intro i
  rw [T_eq b p, S_eq b p]
  change G s b i x y = s.mult i * F s b x y - 2 * T s i x y - 2 * s.lam i * S s b i x y
  unfold S A
  have h := s.lam_ne_zero i
  field_simp
  ring

private lemma angular_sum :
    (∑ i, s.lam i * smoothM s i x y) = y/x * ∑ i, smoothM s i x y := by
  have h (i : Fin k) : s.lam i * smoothM s i x y - y/x * smoothM s i x y =
      Ax s i x y - ((s.n:ℝ)-x)/(2*x) * T s i x y := by
    rw [angular_eq s b i p.1 (lam_sub_z_ne_zero p i)]
    unfold smoothM T qd q
    have hx := x_ne_zero p
    field_simp
    ring
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold Ax
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hn : (∑ j, (s.mult j:ℝ)) = s.n := by simp [Spectrum.n]
  rw [hn, Fx]
  have hx := x_ne_zero p
  field_simp
  ring

private lemma F_xy : HasDerivAt (dx (F s b) x) ((∑ i, smoothM s i x y)/x) y := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => T_y' b p i).div_const x
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (F_x s b p.1 t).deriv)

private lemma F_yx : HasDerivAt (fun t => dy (F s b) t y) ((moments s b).f x y) x := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (S_x' b p i).const_mul (s.lam i)).div_const y
  have e : (moments s b).f x y = (∑ i, smoothM s i x y)/x := (F_xy b p).deriv
  rw [e]
  have he (a : ℝ) : y/x * a / y = a/x := by
    have hx := x_ne_zero p
    have hy := y_ne_zero p
    field_simp

  rw [angular_sum b p, he] at h
  exact h.congr_of_eventuallyEq ((ev_x p).mono fun t ht => (F_y s b ht.1 (y_ne_zero p)).deriv)

private def My (s : Spectrum k) (i : Fin k) (x y : ℝ) :=
  ChiSq.density s.n x * deriv (deriv (cumulative s i)) (y/x) / x

private def Mx (s : Spectrum k) (i : Fin k) (x y : ℝ) :=
  (s.h x - 1/2) * smoothM s i x y - z x y * My s i x y

omit p b in
private lemma density_deriv (s : Spectrum k) (hx : 0 < x) :
    HasDerivAt (ChiSq.density s.n) ((s.h x - 1/2) * ChiSq.density s.n x) x := by
  have h := (q_deriv s hx).div (hasDerivAt_id' x) hx.ne'
  have he : ChiSq.density s.n =ᶠ[𝓝 x] (fun t => q s t / t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact (mul_div_cancel_left₀ _ (ne_of_gt ht)).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  convert! h using 1
  unfold Spectrum.h q
  field_simp
  ring

private lemma M_x' (i : Fin k) :
    HasDerivAt (fun t => (moments s b).M i t y) (Mx s i x y) x := by
  have h := (cumulative_twice s b (lam_sub_z_ne_zero p) i).hasDerivAt
  have hz := (hasDerivAt_const x y).div (hasDerivAt_id' x) (x_ne_zero p)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (show (fun t => (moments s b).M i t y) =ᶠ[𝓝 x]
    (fun t => smoothM s i t y) from (ev_x p).mono fun _ ht => M_eq b ht i)
  convert! (density_deriv s p.1).mul (h.comp x hz) using 1
  simp only [Mx, My, smoothM, z, Function.comp_apply]
  have hx := x_ne_zero p
  field_simp
  ring

private lemma M_y' (i : Fin k) :
    HasDerivAt ((moments s b).M i x) (My s i x y) y := by
  have h := (cumulative_twice s b (lam_sub_z_ne_zero p) i).hasDerivAt
  have hz := (hasDerivAt_id' y).div_const x
  refine HasDerivAt.congr_of_eventuallyEq ?_ (show (moments s b).M i x =ᶠ[𝓝 y]
    smoothM s i x from (ev_y p).mono fun _ ht => M_eq b ht i)
  convert! (h.comp y hz).const_mul (ChiSq.density s.n x) using 1
  unfold My z
  ring

theorem scaling : Scaling s (moments s b) x y := by
  intro i
  unfold dx dy
  rw [(M_x' b p i).deriv, (M_y' b p i).deriv, M_eq b p i, Mx, sub_add_cancel]

theorem mixedT : MixedT (moments s b) x y := by
  intro i
  have h := (cumulative_diff s b i (lam_sub_z_ne_zero p i)).hasDerivAt
  have hz := (hasDerivAt_id' y).div_const x
  have hd := ((h.comp y hz).const_mul (qd s x)).sub (hz.mul (M_y' b p i))
  have he : dx ((moments s b).T i) x =ᶠ[𝓝 y]
      fun t => qd s x * cumulative s i (t/x) - (t/x)*(moments s b).M i x t := by
    filter_upwards [ev_y p] with t ht
    rw [Tx_eq b ht, M_eq b ht]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  unfold dx
  rw [(M_x' b p i).deriv]
  convert! hd using 1
  rw [M_eq b p i]
  unfold Mx qd smoothM z Spectrum.h
  have hx := x_ne_zero p
  field_simp
  ring

theorem partials : Partials (moments s b) x y := by
  constructor
  · exact (F_x s b p.1 y).differentiableAt.hasDerivAt
  · exact (F_y s b p.1 (y_ne_zero p)).differentiableAt.hasDerivAt
  · exact (F_xy b p).differentiableAt.hasDerivAt
  · exact F_yx b p
  · intro i; exact (Gx s b i p.1 y).differentiableAt.hasDerivAt
  · intro i; exact (Gy s b i p.1 y).differentiableAt.hasDerivAt
  · intro i
    exact ((T_x' b p i).congr_of_eventuallyEq (show (fun t => (moments s b).T i t y) =ᶠ[𝓝 x]
      (fun t => T s i t y) from (ev_x p).mono fun _ ht => T_eq b ht i)).differentiableAt.hasDerivAt
  · intro i
    rw [M_eq b p i]
    exact (T_y' b p i).congr_of_eventuallyEq ((ev_y p).mono fun _ ht => T_eq b ht i)
  · intro i
    rw [M_eq b p i]
    exact (S_x' b p i).congr_of_eventuallyEq ((ev_x p).mono fun _ ht => S_eq b ht i)
  · intro i
    exact ((S_y' b p i).congr_of_eventuallyEq (show (moments s b).S i x =ᶠ[𝓝 y]
      S s b i x from (ev_y p).mono fun _ ht => S_eq b ht i)).hasDerivAt
  · intro i; exact (M_x' b p i).differentiableAt.hasDerivAt
  · intro i; exact (M_y' b p i).differentiableAt.hasDerivAt

end

theorem partials_on (gap : Gap k) : OnRegion s gap (Partials (moments s b)) :=
  fun _ _ h => partials b h

theorem ibp_on (gap : Gap k) : OnRegion s gap (IBP s (moments s b)) :=
  fun _ _ h => ibp b h

/-- The Stieltjes measure of the continuous primitive is exactly the weighted
direction law. Thus its derivative agrees almost everywhere with the L4c density. -/
theorem cumulative_ae (s : Spectrum k) (i : Fin k) :
    deriv (cumulative s i) =ᵐ[volume] g s i := by
  have mass (a : Set ℝ) (ha : MeasurableSet a) :
      (∫ t in a, g s i t) = (weightedDir s i).real a := by
    simpa only [g, smul_eq_mul, mul_one, setIntegral_const] using
      (setIntegral_rnDeriv_smul (f := fun _ => (1:ℝ)) (weightedDir_ac s i) ha)
  let c : StieltjesFunction ℝ := ⟨cumulative s i, by
    intro a d had
    rw [cumulative, cumulative, mass _ measurableSet_Iic, mass _ measurableSet_Iic]
    exact measureReal_mono (Iic_subset_Iic.mpr had),
    fun _ => (cumulative_cont s i).continuousWithinAt⟩
  have he : c.measure = weightedDir s i := by
    apply Measure.ext_of_Ioc
    intro a d had
    rw [c.measure_Ioc]
    change ENNReal.ofReal (cumulative s i d - cumulative s i a) = _
    rw [cumulative, cumulative, intervalIntegral.integral_Iic_sub_Iic
      (integrable_g s i).integrableOn (integrable_g s i).integrableOn,
      intervalIntegral.integral_of_le had.le, mass _ measurableSet_Ioc, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := c.ae_hasDerivAt
  rw [he] at h
  exact h.mono fun _ ht => ht.deriv

theorem smoothM_ae (s : Spectrum k) (i : Fin k) :
    (fun p : Plane => smoothM s i p.1 p.2) =ᵐ[volume] M s i := by
  have hm : Measurable (fun p : Plane => smoothM s i p.1 p.2) :=
    ((measurable_gammaPDFReal _ _).comp measurable_fst).mul
      ((measurable_deriv _).comp (measurable_snd.div measurable_fst))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm (measurable_M s i))).mpr
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  have he : ∀ᵐ t ∂Measure.map (· * x⁻¹) volume, deriv (cumulative s i) t = g s i t := by
    rw [Real.map_volume_mul_right (inv_ne_zero hx)]
    exact Measure.ae_smul_measure (cumulative_ae s i) _
  have h := (ae_map_iff (measurable_id'.mul_const x⁻¹).aemeasurable
    (measurableSet_eq_fun (measurable_deriv _) (measurable_g s i))).mp he
  filter_upwards [h] with y hy
  change deriv (cumulative s i) (y * x⁻¹) = g s i (y * x⁻¹) at hy
  simp only [smoothM, M, div_eq_mul_inv, hy]

theorem M_classical_ae (i : Fin k) (gap : Gap k) :
    (fun p : Plane => (moments s b).M i p.1 p.2) =ᵐ[volume.restrict (region s gap)] M s i := by
  filter_upwards [ae_restrict_mem (region_open s gap).measurableSet,
    ae_restrict_of_ae (smoothM_ae s i)] with p hp he
  exact (M_eq b hp i).trans he

theorem continuous_M (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => (moments s b).M i p.1 p.2) (region s gap) := by
  suffices h : ContinuousOn (fun p : Plane => smoothM s i p.1 p.2) (region s gap) from
    h.congr fun _ hp => M_eq b hp i
  rintro ⟨x,y⟩ hp
  have h₁ : ContinuousAt (fun p : Plane => p.1) (x,y) := continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun p : Plane => p.2) (x,y) := continuous_snd.continuousAt
  have hf : ContinuousAt (fun p : Plane => ChiSq.density s.n p.1) (x,y) :=
    (density_deriv s hp.1).continuousAt.comp (f := Prod.fst) (x := (x,y)) h₁
  have hg : ContinuousAt (fun p : Plane => deriv (cumulative s i) (p.2/p.1)) (x,y) :=
    (cumulative_twice s b (lam_sub_z_ne_zero hp) i).continuousAt.comp
      (f := fun p : Plane => p.2/p.1) (x := (x,y)) (h₂.div h₁ (x_ne_zero hp))
  exact (hf.mul hg).continuousWithinAt



/-- Changing the angular representative on a null set preserves both weak
equations. The pointwise statements above use the derivative of the primitive. -/
theorem representative_mixed (i : Fin k) {φ : Plane → ℝ} (hc : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) :
    (∫ p : Plane, G s b i p.1 p.2 * mixedTest φ p) =
      ∫ p : Plane, smoothM s i p.1 p.2 * φ p := by
  rw [weak_mixed s b i hc hs]
  exact integral_congr_ae ((smoothM_ae s i).symm.mul (EventuallyEq.refl _ _))

theorem representative_scaling (s : Spectrum k) (i : Fin k) {φ : Plane → ℝ}
    (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ p : Plane, smoothM s i p.1 p.2 * ((p.1 - s.n - 2) * φ p -
      2 * (p.1 * D φ (1,0) p + p.2 * D φ (0,1) p))) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (weak_scaling s i hc hs)
  filter_upwards [smoothM_ae s i] with p hp
  rw [hp]

theorem continuous_T (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => (moments s b).T i p.1 p.2) (region s gap) := by
  refine ContinuousOn.congr (f := fun p : Plane => T s i p.1 p.2) ?_ (fun _ hp => T_eq b hp i)
  exact fun p hp => (T_cont s i hp.1 p.2).continuousWithinAt

theorem continuous_S (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => (moments s b).S i p.1 p.2) (region s gap) := by
  have h : Continuous (fun p : Plane => A s b i p.1 p.2) :=
    ((continuous_const.mul (continuous_F s b)).sub (continuous_G s b i)).div_const _
  refine ((h.continuousOn.sub (continuous_T b i gap)).div_const (s.lam i)).congr ?_
  rintro ⟨x,y⟩ hp
  simp only [Pi.sub_apply,S_eq b hp, T_eq b hp, S]

theorem continuous_f (gap : Gap k) :
    ContinuousOn (fun p : Plane => (moments s b).f p.1 p.2) (region s gap) := by
  have h := continuousOn_finsetSum (s := Finset.univ) (fun i _ => continuous_M b i gap)
  refine (h.div continuous_fst.continuousOn (fun p hp => x_ne_zero hp)).congr ?_
  exact fun _ hp => (weights hp (partials_on b gap)).f

theorem continuous_My (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => dy ((moments s b).M i) p.1 p.2) (region s gap) := by
  have hz : ContinuousOn (fun p : Plane => z p.1 p.2) (region s gap) :=
    continuous_snd.continuousOn.div continuous_fst.continuousOn (fun _ hp => x_ne_zero hp)
  have hh : ContinuousOn (fun p : Plane => s.h p.1) (region s gap) :=
    continuousOn_const.div (continuousOn_const.mul continuous_fst.continuousOn)
      (fun _ hp => mul_ne_zero two_ne_zero (x_ne_zero hp))
  refine (((((continuousOn_const (c := (s.mult i:ℝ))).mul (continuous_f b gap)).div_const 2).sub
    (hh.mul (continuous_M b i gap))).div (continuousOn_const.sub hz)
      (fun _ hp => lam_sub_z_ne_zero hp i)).congr ?_
  exact fun _ hp => HGM.M_y hp (transport_of_ibp hp (partials_on b gap) (ibp_on b gap)
    (mixedT b hp)) (scaling b hp) i

theorem continuous_Mx (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => dx ((moments s b).M i) p.1 p.2) (region s gap) := by
  have hz : ContinuousOn (fun p : Plane => z p.1 p.2) (region s gap) :=
    continuous_snd.continuousOn.div continuous_fst.continuousOn (fun _ hp => x_ne_zero hp)
  have hh : ContinuousOn (fun p : Plane => s.h p.1) (region s gap) :=
    continuousOn_const.div (continuousOn_const.mul continuous_fst.continuousOn)
      (fun _ hp => mul_ne_zero two_ne_zero (x_ne_zero hp))
  exact (((hh.sub continuousOn_const).mul (continuous_M b i gap)).sub
    (hz.mul (continuous_My b i gap))).congr fun _ hp => HGM.M_x (scaling b hp) i


theorem continuous_Fx (gap : Gap k) :
    ContinuousOn (fun p : Plane => dx (F s b) p.1 p.2) (region s gap) := by
  have h := continuousOn_finsetSum Finset.univ (fun i _ => continuous_T b i gap)
  exact (h.div continuous_fst.continuousOn (fun _ hp => x_ne_zero hp)).congr
    fun _ hp => (weights hp (partials_on b gap)).Fx

theorem continuous_Fy (gap : Gap k) :
    ContinuousOn (fun p : Plane => dy (F s b) p.1 p.2) (region s gap) := by
  have h := continuousOn_finsetSum Finset.univ fun i _ =>
    (continuousOn_const (c := s.lam i)).mul (continuous_S b i gap)
  exact (h.div continuous_snd.continuousOn (fun _ hp => y_ne_zero hp)).congr
    fun _ hp => (weights hp (partials_on b gap)).Fy

theorem continuous_Tx (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => dx ((moments s b).T i) p.1 p.2) (region s gap) := by
  have h := (continuousOn_const (c := (s.mult i:ℝ))).mul (continuous_Fx b gap)
  exact (((h.sub (continuous_T b i gap)).div_const 2).sub
    ((continuousOn_const (c := s.lam i)).mul (continuous_M b i gap))).congr
    fun _ hp => HGM.T_x hp (partials b hp) (ibp_on b gap) i

theorem continuous_Sy (i : Fin k) (gap : Gap k) :
    ContinuousOn (fun p : Plane => dy ((moments s b).S i) p.1 p.2) (region s gap) := by
  have h := (continuousOn_const (c := (s.mult i:ℝ))).mul (continuous_Fy b gap)
  exact ((((h.sub (continuous_S b i gap)).div_const 2).sub
    (continuous_M b i gap)).div_const (s.lam i)).congr
    fun _ hp => HGM.S_y hp (partials b hp) (ibp_on b gap) i

end HGM.Normal
