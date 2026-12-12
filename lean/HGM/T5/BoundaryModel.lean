module
public import HGM.Probability
public import HGM.T5.BoundaryExample

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory HGM.Normal HGM.T5.BoundaryExample
namespace HGM.T5.BoundaryModel

def spec : Spectrum 2 where
  two_le := le_rfl
  lam i := 1 + 2 * (i.val : ℝ)
  pos i := by positivity
  ordered := by
    intro i j hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    linarith
  mult _ := 2
  mult_pos _ := by decide

variable (b : OrthonormalBasis (Index spec) ℝ (Space spec))

def blocks (x : Space spec) : P := (R spec b 0 x, R spec b 1 x)

theorem pair_law : MeasurePreserving (blocks b) (standard (Index spec))
    ((chi 2).prod (chi 2)) := by
  let : IsProbabilityMeasure (chi 2) := chi_prob (by decide)
  exact (measurePreserving_finTwoArrow (chi 2)).comp
    (show MeasurePreserving (fun x i => R spec b i x) (standard (Index spec))
      (Measure.pi fun _ => chi 2) from
      ⟨measurable_pi_iff.mpr (measurable_R spec b), joint_law spec b⟩)

theorem xy (x : Space spec) : (X spec b x, Y spec b x) = L (blocks b x) := by
  norm_num [X, Y, Fin.sum_univ_two, L_apply, blocks, spec]

private theorem positive_chi :
    chi 2 = (volume.restrict (Ioi (0:ℝ))).withDensity (gammaPDF (2/2) (1/2)) := by
  rw [restrict_Ioi_eq_restrict_Ici, ← withDensity_indicator measurableSet_Ici, chi, gammaMeasure]
  push_cast
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · exact (indicator_of_mem hx _).symm
  · simp [indicator, gammaPDF, gammaPDFReal, hx]

theorem product_integral (g : P → ℝ) :
    (∫ r, g r ∂(chi 2).prod (chi 2)) =
    ∫ r in Q, (ChiSq.density 2 r.1 * ChiSq.density 2 r.2) * g r := by
  have hm : Measurable (gammaPDF (2/2) (1/2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [positive_chi, prod_withDensity hm hm, Measure.prod_restrict,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun r : P => gammaPDF (2/2) (1/2) r.1 * gammaPDF (2/2) (1/2) r.2) from (hm.comp measurable_fst).mul (hm.comp measurable_snd))
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with r
  have hn := gammaPDFReal_nonneg (show (0:ℝ) < 2/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)
  simp only [gammaPDF, ChiSq.density, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn _),
    smul_eq_mul, Nat.cast_ofNat]

theorem weighted (w φ : P → ℝ) (hw : Measurable w) (hp : Measurable φ) :
    (∫ x, w (blocks b x) * φ (X spec b x, Y spec b x) ∂standard (Index spec)) =
    ∫ z in W, w (U z,V z) * f z * φ z := by
  simp_rw [xy]
  rw [← integral_map (pair_law b).measurable.aemeasurable
    (show Measurable (fun r => w r * φ (L r)) from hw.mul (hp.comp L.continuous.measurable)).aestronglyMeasurable, (pair_law b).map_eq,
    product_integral, ← densities]
  exact integral_congr_ae (ae_of_all _ fun r => by dsimp; ring)

/-- Testing against arbitrary measurable functions includes all set indicators. -/
theorem three_laws (φ : P → ℝ) (hp : Measurable φ) :
    (∫ x, φ (X spec b x, Y spec b x) ∂standard (Index spec)) =
      (∫ z in W, f z * φ z) ∧
    (∫ x, R spec b 0 x * φ (X spec b x, Y spec b x) ∂standard (Index spec)) =
      (∫ z in W, M₁ z * φ z) ∧
    (∫ x, R spec b 1 x * φ (X spec b x, Y spec b x) ∂standard (Index spec)) =
      (∫ z in W, M₂ z * φ z) := by
  refine ⟨?_, weighted b Prod.fst φ measurable_fst hp, weighted b Prod.snd φ measurable_snd hp⟩
  simpa only [one_mul] using weighted b (fun _ => 1) φ measurable_const hp

theorem measurable_W : MeasurableSet W :=
  (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))

theorem zero_extension (g φ : P → ℝ) :
    (∫ z in W, g z * φ z) = ∫ z, W.indicator g z * φ z := by
  rw [← integral_indicator measurable_W]
  simp only [indicator_mul_left]

theorem boundary_ae (g : P → ℝ) :
    W.indicator g =ᵐ[volume] {z : P | z.1 ≤ z.2 ∧ z.2 ≤ 3*z.1}.indicator g := by
  have h : ∀ᵐ z : P ∂volume, z.2 ≠ z.1 ∧ z.2 ≠ 3*z.1 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_snd measurable_fst).compl.inter
        (measurableSet_eq_fun measurable_snd (measurable_const.mul measurable_fst)).compl)).2
    exact ae_of_all _ fun x => (volume.ae_ne x).and (volume.ae_ne (3*x))
  filter_upwards [h] with z hz
  have he : z ∈ W ↔ z.1 ≤ z.2 ∧ z.2 ≤ 3*z.1 :=
    ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h => ⟨lt_of_le_of_ne h.1 hz.1.symm,
      lt_of_le_of_ne h.2 hz.2⟩⟩
  by_cases hzW : z ∈ W
  · exact (indicator_of_mem hzW g).trans (indicator_of_mem (he.mp hzW) g).symm
  · exact (indicator_of_notMem hzW g).trans (indicator_of_notMem (mt he.mpr hzW) g).symm

theorem normal_boundary {φ : P → ℝ} (hp : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ x, (φ (X spec b x, Y spec b x) / 2 - d (1,1) φ (X spec b x, Y spec b x))
      ∂standard (Index spec)) = 2 * ∫ v in Ioi (0:ℝ), f (v,3*v) * φ (v,3*v) := by
  have hd : Continuous (d (1,1) φ) :=
    (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (three_laws b _ ((hp.continuous.div_const 2).sub hd).measurable).1.trans
    (boundary hp hs)

end HGM.T5.BoundaryModel
