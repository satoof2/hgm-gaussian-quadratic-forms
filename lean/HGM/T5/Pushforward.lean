module

public import HGM.T5.Annihilators
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! Proper projection and pushforward of the Gaussian threshold distribution. -/
noncomputable section
open MeasureTheory Set Filter HGM.Normal HGM.T5.GA
open scoped Topology ContDiff RealInnerProductSpace
namespace HGM.T5.Push
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι]
abbrev Ambient (ι : Type) [Fintype ι] := A (Vec ι)

def support {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : T5.Dist E) :
    Set E := {x | ∀ U : Set E, IsOpen U → x ∈ U →
      ∃ φ : Test E, tsupport φ.val ⊆ U ∧ pair T φ ≠ 0}

theorem closed_support {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : T5.Dist E) : IsClosed (support T) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ ∀ U : Set E, IsOpen U → x ∈ U →
      ∃ φ : Test E, tsupport φ.val ⊆ U ∧ pair T φ ≠ 0 at hx
  push Not at hx
  obtain ⟨U,ho,hu,h⟩ := hx
  refine ⟨U,fun y hy hs => ?_,ho,hu⟩
  obtain ⟨φ,hφ,hne⟩ := hs U ho hy
  exact hne (h φ hφ)

def region (q : Vec ι → P) := {z : Ambient ι | q z.2 ≤ z.1}

def Lower (q : Vec ι → P) := ∃ c : ℝ, 0 < c ∧ ∀ w, c * ‖w‖ ^ 2 ≤ (q w).1

def Proper (S : Set (Ambient ι)) := ∀ K : Set P, IsCompact K →
  IsCompact (S ∩ Prod.fst ⁻¹' K)

variable {q : Vec ι → P}

theorem proper_of_lower (hl : Lower q) {S : Set (Ambient ι)} (hs : IsClosed S)
    (h : S ⊆ region q) : Proper S := by
  intro K hk
  obtain ⟨c,hc,lb⟩ := hl
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (continuous_fst (Y := ℝ)).continuousOn
  refine (hk.prod (isCompact_closedBall (0 : Vec ι) (Real.sqrt (|M| / c)))).of_isClosed_subset
    (hs.inter (hk.isClosed.preimage continuous_fst)) ?_
  intro z hz
  refine ⟨hz.2,?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by positivity),
    le_div_iff₀ hc, mul_comm]
  exact (lb z.2).trans ((h hz.1).1.trans ((Real.le_norm_self _).trans
    ((hm z.1 hz.2).trans (le_abs_self _))))

theorem region_proper (hq : Continuous q) (hl : Lower q) : Proper (region q) :=
  proper_of_lower hl (isClosed_le (hq.comp continuous_snd) continuous_fst) (Subset.refl _)

theorem mult_support {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (T : T5.Dist E) :
    support (mult ha T) ⊆ support T := by
  intro x hx U ho hu
  obtain ⟨φ,hφ,hne⟩ := hx U ho hu
  exact ⟨M ha φ, (tsupport_mul_subset_right (f := a)).trans hφ,hne⟩

variable (hq : ContDiff ℝ ∞ q)

theorem support_u : support (u hq) ⊆ region q := by
  intro z hz
  by_contra hn
  have hc : IsClosed (region q) := isClosed_le (hq.continuous.comp continuous_snd) continuous_fst
  obtain ⟨φ,hφ,hne⟩ := hz _ hc.isOpen_compl hn
  apply hne
  rw [u,regular_pair]
  have he (p : Ambient ι) : φ.val p * density q p = 0 := by
    by_cases h : φ.val p = 0
    · rw [h,zero_mul]
    have hp : p ∉ region q := hφ (subset_closure h)
    unfold region at hp
    rw [density,indicator_of_notMem hp,mul_zero]
  simp_rw [he,integral_zero]

theorem proper_u (hl : Lower q) : Proper (support (u hq)) :=
  proper_of_lower hl (closed_support _) (support_u hq)

def Lift (S : Set (Ambient ι)) (φ : Test P) (ψ : Test (Ambient ι)) :=
  ∀ z ∈ S, ψ.val =ᶠ[𝓝 z] φ.val ∘ Prod.fst

/-- The lift agrees on a neighborhood, so this cutoff also works for derivatives. -/
theorem exists_lift {S : Set (Ambient ι)} (hp : Proper S) (φ : Test P) :
    ∃ ψ, Lift S φ ψ := by
  obtain ⟨r,hr⟩ := ((hp _ (compact φ)).image continuous_snd).isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : Vec ι) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  let ψ := fun z : Ambient ι => φ.val z.1 * Complex.ofRealCLM (b z.2)
  have hc : ContDiff ℝ ∞ ψ :=
    ((smooth φ).comp contDiff_fst).mul (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_snd))
  have hs : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((compact φ).prod b.hasCompactSupport)
    intro z hz
    change φ.val z.1 * Complex.ofRealCLM (b z.2) ≠ 0 at hz
    exact ⟨subset_closure (left_ne_zero_of_mul hz),subset_closure
      (show b z.2 ≠ 0 from fun he => hz (by rw [he,map_zero,mul_zero]))⟩
  refine ⟨⟨ψ,hc,hs⟩,fun z hz => ?_⟩
  by_cases ht : z.1 ∈ tsupport φ.val
  · have hdist : dist z.2 0 ≤ r := Metric.mem_closedBall.mp (hr ⟨z,⟨hz,ht⟩,rfl⟩)
    have hball : z.2 ∈ Metric.ball 0 b.rIn :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (hdist.trans (le_abs_self _)) (by dsimp [b]; linarith))
    filter_upwards [continuous_snd.continuousAt (Metric.isOpen_ball.mem_nhds hball)] with p hp
    change φ.val p.1 * Complex.ofRealCLM (b p.2) = φ.val p.1
    simp [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)]
  · filter_upwards [continuous_fst.continuousAt ((isClosed_tsupport φ.val).isOpen_compl.mem_nhds ht)]
      with p hp
    have he : φ.val p.1 = 0 := by
      by_contra h
      exact hp (subset_closure h)
    change φ.val p.1 * Complex.ofRealCLM (b p.2) = φ.val p.1
    rw [he,zero_mul]

def Projects (S : Set (Ambient ι)) (T : T5.Dist (Ambient ι)) (F : T5.Dist P) :=
  Proper S ∧ support T ⊆ S ∧ ∀ φ, (∃ ψ, Lift S φ ψ) ∧
    ∀ ψ, Lift S φ ψ → pair T ψ = pair F φ


theorem rho_pdf (w : Vec ι) : rho w = (Normal.pdf w : ℂ) := by
  have hn : 0 ≤ 2 * Real.pi := by positivity
  have he (m : ℕ) : (2 * Real.pi) ^ (-(m : ℝ) / 2) = scale m := by
    rw [show -(m:ℝ) / 2 = -((1/2:ℝ) * m) by ring, Real.rpow_neg hn,
      Real.rpow_mul_natCast hn, ← Real.sqrt_eq_rpow, scale, one_div, inv_pow]
  simp only [rho, Normal.pdf, finrank_euclideanSpace, he, real_inner_self_eq_norm_sq,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofRealCLM_apply]
  congr 2
  ring

def mass (q : Vec ι → P) (a : Vec ι → ℝ) (z : P) :=
  ∫ w in {w | q w ≤ z}, a w ∂standard ι

theorem marginal (hc : Continuous q) (a : Vec ι → ℝ) (z : P) :
    (∫ w, (a w : ℂ) * density q (z,w)) = ↑(mass q a z) := by
  have hm : MeasurableSet {w | q w ≤ z} := (isClosed_le hc continuous_const).measurableSet
  have hp : Continuous (Normal.pdf (ι := ι)) := by unfold Normal.pdf; fun_prop
  have hn (w : Vec ι) : 0 ≤ Normal.pdf w := by unfold Normal.pdf scale; positivity
  rw [mass, ← integral_indicator hm,standard,
    integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with w
  by_cases h : q w ≤ z <;>
    simp [density,indicator,h,ENNReal.toReal_ofReal (hn _),rho_pdf,mul_comm]

def cdf (q : Vec ι → P) (z : P) := (standard ι).real {w | q w ≤ z}

theorem marginal_cdf (hc : Continuous q) (z : P) :
    (∫ w, density q (z,w)) = ↑(cdf q z) := by
  simpa [mass,cdf,setIntegral_const] using marginal hc (fun _ => 1) z

theorem local_cdf (hc : Continuous q) : LocallyIntegrable (cdf q) volume := by
  have hm : MeasurableSet {p : Vec ι × P | q p.1 ≤ p.2} :=
    (isClosed_le (hc.comp continuous_fst) continuous_snd).measurableSet
  have he (z : P) : cdf q z =
      ∫ w, ({p : Vec ι × P | q p.1 ≤ p.2}.indicator (fun _ => (1:ℝ))) (w,z) ∂standard ι := by
    have hs : MeasurableSet {w | q w ≤ z} := (isClosed_le hc continuous_const).measurableSet
    exact (integral_indicator_one (μ := standard ι) hs).symm
  refine (locallyIntegrable_const (1:ℝ)).mono ?_ ?_
  · simp_rw [show cdf q = _ from funext he]
    exact ((measurable_const.indicator hm).stronglyMeasurable.integral_prod_left'
      (μ := standard ι)).aestronglyMeasurable
  · filter_upwards with z
    simp [cdf,abs_of_nonneg measureReal_nonneg,measureReal_le_one]

theorem pairing_weight (a : Vec ι → ℝ) (φ : Test P) (ψ : Test (Ambient ι))
    (hψ : Lift (region q) φ ψ) (χ : Test (Ambient ι))
    (hχ : ∀ p, χ.val p = (a p.2 : ℂ) * ψ.val p) :
    pair (u hq) χ = ∫ z, φ.val z * (mass q a z : ℂ) := by
  have hi := test_integrable (local_u hq) χ
  rw [u, regular_pair, Measure.volume_eq_prod, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [← marginal hq.continuous, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [hχ]
  by_cases h : q w ≤ z
  · rw [(hψ (z,w) h).eq_of_nhds]
    simp [mul_left_comm,mul_assoc]
  · simp [density,indicator,h]

theorem push_cdf (hl : Lower q) :
    Projects (region q) (u hq) (regular (complex_local (local_cdf hq.continuous))) := by
  have hp := region_proper hq.continuous hl
  refine ⟨hp,support_u hq,fun φ => ⟨exists_lift hp φ,fun ψ hψ => ?_⟩⟩
  rw [regular_pair]
  simpa [mass,cdf,setIntegral_const] using pairing_weight hq (fun _ => 1) φ ψ hψ ψ
    (fun p => by simp)


theorem lower_forms (B C : Vec ι →L[ℝ] Vec ι) (hB : ∀ w ≠ 0, 0 < ⟪w,B w⟫) :
    Lower (forms B C) := by
  have unit (w : Vec ι) (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Vec ι) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,Real.norm_eq_abs, abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  by_cases hn : (Metric.sphere (0 : Vec ι) 1).Nonempty
  · obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0 : Vec ι) 1).exists_isMinOn (f := fun w => ⟪w,B w⟫) hn
      (continuous_id.inner B.continuous).continuousOn
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hv
    refine ⟨_,hB v hv0,fun w => ?_⟩
    by_cases hw : w = 0
    · simp [forms,hw]
    have hm : ⟪v,B v⟫ ≤ ⟪‖w‖⁻¹ • w, B (‖w‖⁻¹ • w)⟫ := hmin (unit w hw)
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hm
    change ⟪v,B v⟫ * ‖w‖ ^ 2 ≤ ⟪w,B w⟫
    apply (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖w‖)).trans
    have hp := norm_ne_zero_iff.mpr hw
    exact le_of_eq (by field_simp)
  · refine ⟨1,one_pos,fun w => ?_⟩
    have hw : w = 0 := by
      by_contra hw
      exact hn ⟨_,unit w hw⟩
    simp [hw,forms]

theorem forms_project (B C : Vec ι →L[ℝ] Vec ι) (hB : ∀ w ≠ 0, 0 < ⟪w,B w⟫) :
    Projects (region (forms B C)) (u (forms_smooth B C))
      (regular (complex_local (local_cdf (forms_smooth B C).continuous))) :=
  push_cdf _ (lower_forms B C hB)

theorem negative_x (hl : Lower q) (z : P) (hx : z.1 < 0) : cdf q z = 0 := by
  obtain ⟨c,hc,h⟩ := hl
  have he : {w | q w ≤ z} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    exact (not_le.mpr hx) ((mul_nonneg hc.le (sq_nonneg ‖w‖)).trans ((h w).trans hw.1))
  simp [cdf,he]

theorem zero_x [Nonempty ι] (hl : Lower q) (y : ℝ) : cdf q (0,y) = 0 := by
  obtain ⟨c,hc,h⟩ := hl
  have he : {w | q w ≤ (0,y)} ⊆ ({0} : Set (Vec ι)) := by
    intro w hw
    change w = 0
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    exact (not_le.mpr (show 0 < c * ‖w‖ ^ 2 by positivity)) ((h w).trans hw.1)
  unfold cdf Measure.real standard
  rw [measure_mono_null he (withDensity_absolutelyContinuous _ _ (measure_singleton _)),
    ENNReal.toReal_zero]

section Spectral
variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))

theorem smooth_R (i : Fin k) : ContDiff ℝ ∞ (R s b i) := by
  unfold R
  apply ContDiff.sum
  intro j _
  rw [show (fun x => (b.repr x ⟨i,j⟩)^2) = (fun x => ⟪b ⟨i,j⟩,x⟫^2) by
    funext x; rw [b.repr_apply_apply]]
  exact (contDiff_const.inner ℝ contDiff_id).pow 2

theorem smooth_point : ContDiff ℝ ∞ (Weights.point s b) :=
  (ContDiff.sum fun i _ => smooth_R s b i).prodMk
    (ContDiff.sum fun i _ => contDiff_const.mul (smooth_R s b i))

theorem lower_point : Lower (Weights.point s b) :=
  ⟨1,one_pos,fun w => by simp [Weights.point,X_eq]⟩

def base := u (smooth_point s b)
def factor (i : Fin k) : Ambient (Index s) → ℂ := fun p => ↑(R s b i p.2)
theorem smooth_factor (i : Fin k) : ContDiff ℝ ∞ (factor s b i) :=
  Complex.ofRealCLM.contDiff.comp ((smooth_R s b i).comp contDiff_snd)
def weighted (i : Fin k) := mult (smooth_factor s b i) (base s b)

theorem weighted_proper (i : Fin k) : Proper (support (weighted s b i)) :=
  proper_of_lower (lower_point s b) (closed_support _)
    ((mult_support _ _).trans (support_u (smooth_point s b)))

theorem push_F : Projects (region (Weights.point s b)) (base s b) (Weights.F s b) :=
  push_cdf (smooth_point s b) (lower_point s b)

theorem push_G (i : Fin k) :
    Projects (region (Weights.point s b)) (weighted s b i) (Weights.G s b i) := by
  have hp := region_proper (smooth_point s b).continuous (lower_point s b)
  refine ⟨hp,(mult_support _ _).trans (support_u (smooth_point s b)),
    fun φ => ⟨exists_lift hp φ,fun ψ hψ => ?_⟩⟩
  exact pairing_weight (smooth_point s b) (R s b i) φ ψ hψ
    (M (smooth_factor s b i) ψ) (fun _ => rfl)

theorem marginal_G (i : Fin k) (z : P) :
    (∫ w, (R s b i w : ℂ) * density (Weights.point s b) (z,w)) = ↑(G s b i z.1 z.2) :=
  marginal (smooth_point s b).continuous (R s b i) z

theorem marginal_F (z : P) :
    (∫ w, density (Weights.point s b) (z,w)) = ↑(F s b z.1 z.2) :=
  marginal_cdf (smooth_point s b).continuous z

theorem negative_y (x y : ℝ) (hy : y < 0) :
    F s b x y = 0 ∧ ∀ i, G s b i x y = 0 := by
  have he : event s b x y = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    have hn : 0 ≤ Y s b w := Finset.sum_nonneg fun i _ =>
      mul_nonneg (s.pos i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (not_le.mpr hy) (hn.trans hw.2)
  simp [F,G,he]

theorem nonpositive_x (x y : ℝ) (hx : x ≤ 0) :
    F s b x y = 0 ∧ ∀ i, G s b i x y = 0 := by
  let i : Fin k := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) s.two_le⟩
  have : Nonempty (Index s) := ⟨⟨i,⟨0,s.mult_pos i⟩⟩⟩
  have he : event s b x y ⊆ ({0} : Set (Space s)) := by
    intro w hw
    have h := hw.1.trans hx
    rw [X_eq] at h
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  have hn : standard (Index s) (event s b x y) = 0 :=
    measure_mono_null he (withDensity_absolutelyContinuous _ _ (measure_singleton _))
  simp [F,G,Measure.real,hn,Measure.restrict_eq_zero.mpr hn]

theorem point_forms (B : Space s →L[ℝ] Space s)
    (he : ∀ j, B (b j) = s.lam j.1 • b j) :
    Weights.point s b = forms (ContinuousLinearMap.id ℝ _) B := by
  funext w
  apply Prod.ext
  · exact (X_eq s b w).trans (real_inner_self_eq_norm_sq w).symm
  · exact (Y_eq s b B.toLinearMap he w).trans (real_inner_comm _ _)

end Spectral
end HGM.T5.Push
