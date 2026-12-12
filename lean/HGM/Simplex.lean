module
public import HGM.Scaling
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace HGM.Normal.Simplex
variable {n : ℕ}
abbrev E (n : ℕ) := Fin n → ℝ

def weights (u : E n) : E (n+1) := Fin.cons (1 - ∑ i, u i) u
def tail (p : E (n+1)) : E n := fun i => p i.succ
def chart (p : E (n+1)) : E (n+1) :=
  Fin.cons (p 0 - ∑ i : Fin n, p 0 * p i.succ) (fun i => p 0 * p i.succ)

theorem chart_eq (p : E (n+1)) (i) : chart p i = p 0 * weights (tail p) i := by
  cases i using Fin.cases <;> simp [chart, weights, tail, mul_sub, Finset.mul_sum]

abbrev pr (i : Fin (n+1)) : E (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj i
def row (p : E (n+1)) (i : Fin n) := p 0 • pr i.succ + p i.succ • pr 0
def jac (p : E (n+1)) : E (n+1) →L[ℝ] E (n+1) :=
  ContinuousLinearMap.pi (Fin.cons (pr 0 - ∑ i, row p i) (row p))

theorem derivative (p : E (n+1)) : HasFDerivAt chart (jac p) p := by
  have h (i : Fin n) : HasFDerivAt (fun q : E (n+1) => q 0 * q i.succ) (row p i) p :=
    (hasFDerivAt_apply 0 p).mul (hasFDerivAt_apply i.succ p)
  unfold jac
  apply hasFDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [chart, Fin.cons_zero]
    exact (hasFDerivAt_apply 0 p).sub (HasFDerivAt.fun_sum fun i _ => h i)
  | succ i => simpa only [chart, Fin.cons_succ] using h i

theorem jacobian (p : E (n+1)) : (jac p).det = p 0 ^ n := by
  let A := LinearMap.toMatrix' (jac p).toLinearMap
  have h (j) : (∑ i, A i) j = (Pi.single j (1:ℝ) : E (n+1)) 0 := by
    erw [Finset.sum_apply, Fin.sum_univ_succ]
    simp only [A, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, jac,
      ContinuousLinearMap.pi_apply, Fin.cons_zero, Fin.cons_succ]
    simp [pr]
  have hs (i : Fin n) (j) : A i.succ j =
      p 0 * (Pi.single j (1:ℝ) : E (n+1)) i.succ +
      p i.succ * (Pi.single j (1:ℝ) : E (n+1)) 0 := by
    simp [A, LinearMap.toMatrix'_apply, jac, row, pr]
  let B := A.updateRow 0 (∑ i, A i)
  have he : B.det = A.det := by
    simpa [B] using Matrix.det_updateRow_sum A 0 (fun _ => 1)
  change LinearMap.det (jac p).toLinearMap = _
  rw [← LinearMap.det_toMatrix', ← he, Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [B, h, hs]
  · intro i j hij
    change i < j at hij
    have hj : (0 : Fin (n+1)) ≠ j := ne_of_lt (lt_of_le_of_lt (Fin.zero_le i) hij)
    cases i using Fin.cases <;> simp [B, h, hs, hj, hij.ne]

theorem direction_nonzero (s : Spectrum (n+1)) (u : E n) :
    fderiv ℝ (fun v => Z s (weights v)) u ≠ 0 := by
  let i : Fin n := ⟨0, by have := s.two_le; omega⟩
  have he : (fun v => Z s (weights v)) = fun v : E n =>
      s.lam 0 + ∑ j, (s.lam j.succ - s.lam 0) * v j := by
    funext v
    simp [Z, weights, Fin.sum_univ_succ, sub_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    ring
  rw [he]
  let a (j : Fin n) : E n →L[ℝ] ℝ :=
    (s.lam j.succ - s.lam 0) • ContinuousLinearMap.proj j
  have hd (j) : HasFDerivAt (fun v : E n => (s.lam j.succ - s.lam 0) * v j) (a j) u :=
    (hasFDerivAt_apply j u).const_mul _
  rw [((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j).const_add (s.lam 0)).fderiv]
  intro h
  have h' := DFunLike.congr_fun h (Pi.single i 1)
  simp [a, Pi.single_apply] at h'
  exact (sub_ne_zero.mpr (s.ordered (Fin.succ_pos i)).ne') h'

open Real
variable (α : E (n+1))

def pdf (x : E (n+1)) := ∏ i, gammaPDFReal (α i) 1 (x i)
def density (u : E n) :=
  Gamma (∑ i, α i) / (∏ i, Gamma (α i)) * ∏ i, weights u i ^ (α i - 1)

theorem sum_weights (u : E n) : ∑ i, weights u i = 1 := by
  simp [weights, Fin.sum_univ_succ]

theorem factor (ha : ∀ i, 0 < α i) (p : E (n+1)) (hr : 0 < p 0)
    (hw : ∀ i, 0 < weights (tail p) i) :
    |(jac p).det| * pdf α (chart p) =
      gammaPDFReal (∑ i, α i) 1 (p 0) * density α (tail p) := by
  have hA := Gamma_pos_of_pos (Finset.sum_pos (s := Finset.univ) (fun i _ => ha i)
    Finset.univ_nonempty)
  have hex : (∑ i, -(p 0 * weights (tail p) i)) = -p 0 := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_weights, mul_one]
  have hp : p 0 ^ n * ∏ i, p 0 ^ (α i - 1) = p 0 ^ ((∑ i, α i) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sum_of_pos hr, ← Real.rpow_add hr]
    congr 1
    simp [Finset.sum_sub_distrib]
    ring
  simp only [jacobian, abs_of_pos (pow_pos hr n), pdf, chart_eq, gammaPDFReal,
    ite_eq_left (mul_pos hr (hw _)).le, ite_eq_left hr.le, one_rpow, one_mul,
    Real.mul_rpow hr.le (hw _).le, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_const_one, ← Real.exp_sum, hex, density]
  rw [← hp]
  field_simp

private theorem gamma_int {a : ℝ} (ha : 0 < a) : Integrable (gammaPDFReal a 1) := by
  refine ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha one_pos))]
  exact (lintegral_gammaPDF_eq_one ha one_pos).trans_lt ENNReal.one_lt_top


private theorem product_law (ha : ∀ i, 0 < α i) :
    Measure.pi (fun i => gammaMeasure (α i) 1) =
      volume.withDensity (fun x => ENNReal.ofReal (pdf α x)) := by
  classical
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) one_pos
  have hi : Integrable (pdf α) := Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i => gammaPDFReal (α i) 1) fun i => gamma_int (ha i)

  refine Measure.pi_eq fun s hs => ?_
  have hS := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gammaPDFReal_nonneg (ha i) one_pos _),
    ← integral_indicator hS]
  have he : (univ.pi s).indicator (pdf α) =
      fun x => ∏ i, (s i).indicator (gammaPDFReal (α i) 1) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (by simpa [mem_pi] using hx)]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i) _).symm
    · rw [indicator_of_notMem (by simpa [mem_pi] using hx)]
      push Not at hx
      obtain ⟨i, hi'⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _)).symm
  rw [he, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin (n+1) => ℝ) (fun i => (s i).indicator (gammaPDFReal (α i) 1))]
  simp_rw [integral_indicator (hs _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gammaPDFReal_nonneg (ha i) one_pos))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gammaMeasure, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (gamma_int (ha i)).integrableOn
    (ae_of_all _ (gammaPDFReal_nonneg (ha i) one_pos))

def simplex : Set (E n) := {u | ∀ i, 0 < weights u i}

private theorem total (p : E (n+1)) : ∑ i, chart p i = p 0 := by
  simp_rw [chart_eq]
  rw [← Finset.mul_sum, sum_weights, mul_one]

private theorem inverse (p : E (n+1)) (h : 0 < p 0) :
    proportions (chart p) = weights (tail p) := by
  funext i
  rw [proportions, total, chart_eq, mul_div_cancel_left₀ _ h.ne']

private theorem image (t : Set (E (n+1))) :
    chart '' {p | 0 < p 0 ∧ tail p ∈ weights ⁻¹' t ∩ simplex} =
      proportions ⁻¹' t ∩ {x | ∀ i, 0 < x i} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hr, ht, hw⟩, rfl⟩
    exact ⟨show proportions (chart p) ∈ t by rwa [inverse p hr],
      fun i => by rw [chart_eq]; exact mul_pos hr (hw i)⟩
  rintro ⟨ht, hx⟩
  have hr := Finset.sum_pos (s := Finset.univ) (fun i _ => hx i) Finset.univ_nonempty
  let p : E (n+1) := Fin.cons (∑ i, x i) (tail (proportions x))
  have h0 : p 0 = ∑ i, x i := by simp [p]
  have hw : weights (tail p) = proportions x := by
    have hs : ∑ i, proportions x i = 1 := by
      unfold proportions
      rw [← Finset.sum_div, div_self hr.ne']
    rw [Fin.sum_univ_succ] at hs
    funext i
    cases i using Fin.cases <;> simp [weights, tail, p]
    linarith
  refine ⟨p, ⟨h0.symm ▸ hr, ?_, ?_⟩, ?_⟩
  · show weights (tail p) ∈ t
    rwa [hw]
  · intro i
    rw [hw]
    exact div_pos (hx i) hr
  · funext i
    rw [chart_eq, hw, h0, proportions, mul_div_cancel₀ _ hr.ne']

private theorem gamma_pos_ae (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  change gammaMeasure a 1 (Iic 0) = 0
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic, ← restrict_Iio_eq_restrict_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem mw : Measurable (weights (n := n)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases <;> simp [weights] <;> fun_prop

private theorem radial (ha : ∀ i, 0 < α i) (S : Set (E n)) (hs : MeasurableSet S) :
    ∫⁻ p : E (n+1) in {p | 0 < p 0 ∧ tail p ∈ S},
      gammaPDF (∑ i, α i) 1 (p 0) * ENNReal.ofReal (density α (tail p)) =
    ∫⁻ u in S, ENNReal.ofReal (density α u) := by
  let a := ∑ i, α i
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure
    (Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty) one_pos
  have h : ∫⁻ r in Ioi (0:ℝ), gammaPDF a 1 r = 1 := by
    rw [← withDensity_apply _ measurableSet_Ioi]
    exact (measure_congr (ae_eq_univ.mpr (gamma_pos_ae a))).trans (measure_univ)
  have hd : Measurable (fun u => ENNReal.ofReal (density α u)) := by
    have hw := mw (n := n)
    unfold density
    fun_prop
  have hg : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hh := (he.restrict_preimage (s := Ioi (0:ℝ) ×ˢ S) (measurableSet_Ioi.prod hs)).lintegral_comp_emb
    e.measurableEmbedding (fun z => gammaPDF a 1 z.1 * ENNReal.ofReal (density α z.2))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hg.aemeasurable hd.aemeasurable, h, one_mul] at hh
  exact hh

theorem dirichlet_density (ha : ∀ i, 0 < α i) :
    dirichlet α = ((volume.restrict simplex).withDensity
      (fun u => ENNReal.ofReal (density α u))).map weights := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) one_pos
  let μ := Measure.pi (fun i => gammaMeasure (α i) 1)
  have hp : ∀ᵐ x ∂μ, ∀ i, 0 < x i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun j => gammaMeasure (α j) 1) i).quasiMeasurePreserving.ae
      (gamma_pos_ae _)
  ext t ht
  let S := weights ⁻¹' t ∩ simplex
  have hs : MeasurableSet S := (mw ht).inter (by
    simp only [simplex, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp mw))
  let U : Set (E (n+1)) := {p | 0 < p 0 ∧ tail p ∈ S}
  have hu : MeasurableSet U := (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    ((show Measurable tail by unfold tail; fun_prop) hs)
  have inj : InjOn chart U := by
    intro p hp q hq he
    have h0 := (total p).symm.trans ((congrArg (fun x => ∑ i, x i) he).trans (total q))
    have hw := (inverse p hp.1).symm.trans ((congrArg proportions he).trans (inverse q hq.1))
    funext i
    cases i using Fin.cases
    · exact h0
    · rename_i j
      simpa [weights, tail] using congrFun hw j.succ
  have hc : μ (proportions ⁻¹' t) = μ (chart '' U) := by
    rw [show chart '' U = _ from image t]
    apply measure_congr
    filter_upwards [hp] with x hx
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  rw [dirichlet, Measure.map_apply measurable_proportions ht, hc, Measure.map_apply mw ht,
    withDensity_apply _ (mw ht), Measure.restrict_restrict (mw ht), ← radial α ha S hs]
  unfold μ
  rw [product_law α ha, withDensity_apply _ (by
    rw [show chart '' U = _ from image t]
    simp only [Set.ofPred_forall]
    exact (measurable_proportions ht).inter (MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply i))),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hu
      (fun p _ => (derivative p).hasFDerivWithinAt) inj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hu] with p hp
  have hA := Finset.sum_pos (s := Finset.univ) (fun i _ => ha i) Finset.univ_nonempty
  rw [← ENNReal.ofReal_mul (abs_nonneg _), factor α ha p hp.1 hp.2.2,
    ENNReal.ofReal_mul (gammaPDFReal_nonneg hA one_pos _)]
  rfl

end HGM.Normal.Simplex
