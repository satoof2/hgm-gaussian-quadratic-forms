module

public import HGM.Probability

@[expose] public section
set_option maxHeartbeats 1000000


/-! The total squared radius and the vector of block proportions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal

namespace HGM.Normal

variable {k : ℕ}

def proportions (r : Fin k → ℝ) (i : Fin k) := r i / ∑ j, r j

/-- Dirichlet law via normalized independent unit-rate Gamma variables. -/
def dirichlet (α : Fin k → ℝ) : Measure (Fin k → ℝ) :=
  (Measure.pi (fun i => gammaMeasure (α i) 1)).map proportions

theorem measurable_proportions : Measurable (proportions (k := k)) := by
  unfold proportions
  fun_prop

private lemma gamma_scale_pdf (a : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    gammaPDF a c x = ENNReal.ofReal c * gammaPDF a 1 (c * x) := by
  unfold gammaPDF
  rw [← ENNReal.ofReal_mul hc.le]
  congr 1
  by_cases hx : 0 ≤ x
  · simp only [gammaPDFReal, ite_eq_left hx, ite_eq_left (mul_nonneg hc.le hx), one_rpow, one_mul,
      Real.mul_rpow hc.le hx, Real.rpow_sub_one hc.ne']
    calc
      _ = (c * (c ^ a / c)) / Gamma a * x ^ (a - 1) * exp (-(c * x)) := by
        rw [mul_div_cancel₀ _ hc.ne']
      _ = _ := by ring
  · simp [gammaPDFReal, hx, not_le.mpr (mul_neg_of_pos_of_neg hc (not_le.mp hx))]

/-- Multiplying a Gamma variable by its rate gives unit rate. -/
theorem gamma_unit_rate (a : ℝ) {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x => c * x) (gammaMeasure a c) (gammaMeasure a 1) := by
  have hm : Measurable (fun x => c * x) := by fun_prop
  refine ⟨hm, ?_⟩
  ext t ht
  have hg : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [Measure.map_apply hm ht, gammaMeasure, gammaMeasure, withDensity_apply _ (hm ht),
    withDensity_apply _ ht, ← lintegral_indicator ht, ← lintegral_indicator (hm ht)]
  conv_rhs => rw [← Real.smul_map_volume_mul_left hc.ne', lintegral_smul_measure,
    lintegral_map (hg.indicator ht) hm, abs_of_pos hc, smul_eq_mul,
    ← lintegral_const_mul _ (show Measurable (fun x => t.indicator (gammaPDF a 1) (c * x))
      from (hg.indicator ht).comp hm)]
  apply lintegral_congr
  intro x
  by_cases hx : c * x ∈ t
  · rw [indicator_of_mem (show x ∈ (fun y => c * y) ⁻¹' t from hx),
      indicator_of_mem hx, gamma_scale_pdf a hc]
  · rw [indicator_of_notMem (show x ∉ (fun y => c * y) ⁻¹' t from hx),
      indicator_of_notMem hx, mul_zero]

theorem proportions_law (α : Fin k → ℝ) (hα : ∀ i, 0 < α i) {c : ℝ} (hc : 0 < c) :
    (Measure.pi (fun i => gammaMeasure (α i) c)).map proportions = dirichlet α := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) one_pos
  have h := measurePreserving_pi _ _ (fun i => gamma_unit_rate (α i) hc)
  rw [dirichlet, ← h.map_eq, Measure.map_map measurable_proportions h.measurable]
  congr 1
  funext r i
  simp only [Function.comp_apply, proportions, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

variable (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))

theorem index_nonempty : Nonempty (Index s) := by
  let i : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) s.two_le⟩
  exact ⟨⟨i, ⟨0, s.mult_pos i⟩⟩⟩

theorem n_pos : 0 < s.n := by
  let := index_nonempty s
  rw [← card_index]
  exact Fintype.card_pos

theorem X_law : (standard (Index s)).map (X s b) = chi s.n := by
  let := index_nonempty s
  simpa only [funext (X_eq s b), card_index] using (norm_sq_law (Index s)).map_eq

theorem X_pos : ∀ᵐ x ∂standard (Index s), 0 < X s b x := by
  let := index_nonempty s
  have h : ∀ᵐ x ∂(volume : Measure (Space s)), x ≠ 0 := by
    simp [ae_iff]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h] with x hx
  rw [X_eq]
  exact pow_pos (norm_pos_iff.mpr hx) _

def W (x : Space s) (i : Fin k) := R s b i x / X s b x

theorem measurable_X : Measurable (X s b) :=
  Finset.measurable_sum _ fun i _ => measurable_R s b i

theorem measurable_W : Measurable (W s b) :=
  measurable_pi_iff.mpr fun i => (measurable_R s b i).div (measurable_X s b)

def shape (i : Fin k) : ℝ := s.mult i / 2

theorem shape_pos (i : Fin k) : 0 < shape s i := by
  have h : (0:ℝ) < s.mult i := by exact_mod_cast s.mult_pos i
  unfold shape
  positivity

theorem W_law : (standard (Index s)).map (W s b) = dirichlet (shape s) := by
  have hm := measurable_pi_iff.mpr (measurable_R s b)
  change (standard (Index s)).map (proportions ∘ (fun x i => R s b i x)) = _
  rw [← Measure.map_map measurable_proportions hm, joint_law]
  exact proportions_law _ (shape_pos s) (show (0:ℝ) < 1/2 by norm_num)

theorem R_pos (i : Fin k) : ∀ᵐ x ∂standard (Index s), 0 < R s b i x := by
  rw [← ae_map_iff (measurable_R s b i).aemeasurable (p := fun y => 0 < y) measurableSet_Ioi,
    R_law, ae_iff]
  simp only [not_lt]
  change chi (s.mult i) (Iic 0) = 0
  rw [chi, gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← restrict_Iio_eq_restrict_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem W_simplex : ∀ᵐ x ∂standard (Index s), (∀ i, 0 < W s b x i) ∧ ∑ i, W s b x i = 1 := by
  filter_upwards [X_pos s b, ae_all_iff.mpr (R_pos s b)] with x hx hr
  refine ⟨fun i => div_pos (hr i) hx, ?_⟩
  unfold W
  rw [← Finset.sum_div]
  exact div_self hx.ne'

theorem W_smul (x : Space s) {c : ℝ} (hc : c ≠ 0) : W s b (c • x) = W s b x := by
  have hr (i) : R s b i (c • x) = c^2 * R s b i x := by
    simp [R, map_smul, PiLp.smul_apply, mul_pow, Finset.mul_sum]
  funext i
  simp only [W, X, hr, ← Finset.mul_sum, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private abbrev UnitDir := sphere (0 : Space s) 1

private def angular (t : Set (Fin k → ℝ)) :=
  ((fun u : UnitDir s => W s b u.val) ⁻¹' t).indicator (fun _ => (1 : ℝ≥0∞))

private def radialPart (a : Set ℝ) :=
  ((fun r : Ioi (0:ℝ) => r.val^2) ⁻¹' a).indicator
    (fun r => ENNReal.ofReal (scale (Fintype.card (Index s)) * exp (-r.val^2/2)))

/-- Before normalization, a rectangle in (X,W) has a radial and an angular factor. -/
private theorem polar_rectangle {a : Set ℝ} {t : Set (Fin k → ℝ)}
    (ha : MeasurableSet a) (ht : MeasurableSet t) :
    standard (Index s) (X s b ⁻¹' a ∩ W s b ⁻¹' t) =
      (∫⁻ u, angular s b t u ∂(volume : Measure (Space s)).toSphere) *
      ∫⁻ r, radialPart s a r ∂Measure.volumeIoiPow (Module.finrank ℝ (Space s) - 1) := by
  let := index_nonempty s
  have hA : Measurable (angular s b t) :=
    measurable_const.indicator (((measurable_W s b).comp measurable_subtype_coe) ht)
  have hR : Measurable (radialPart s a) := by
    unfold radialPart
    exact Measurable.indicator (by fun_prop) ((show Measurable (fun r : Ioi (0:ℝ) => r.val^2)
      by fun_prop) ha)
  have he := ((measurable_X s b) ha).inter ((measurable_W s b) ht)
  let p := homeomorphUnitSphereProd (Space s)
  let g := fun z : UnitDir s × Ioi (0:ℝ) => angular s b t z.1 * radialPart s a z.2
  have hp := (volume : Measure (Space s)).measurePreserving_homeomorphUnitSphereProd
  rw [standard, withDensity_apply _ he, ← lintegral_indicator he,
    ← lintegral_prod_mul hA.aemeasurable hR.aemeasurable,
    ← hp.lintegral_comp_emb p.measurableEmbedding g]
  let f := (X s b ⁻¹' a ∩ W s b ⁻¹' t).indicator (fun x => ENNReal.ofReal (pdf x))
  have hf : (∫⁻ x : ({0}ᶜ : Set (Space s)), f x.val ∂volume.comap Subtype.val) =
      ∫⁻ x, f x := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  refine hf.symm.trans (lintegral_congr fun x => ?_)
  have hx : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  change f x.val = angular s b t (p x).1 * radialPart s a (p x).2
  have hdir : (p x).1.val = ‖x.val‖⁻¹ • x.val := one_smul ℝ _
  have hr : (p x).2.val = ‖x.val‖ := div_one _
  simp only [f, angular, radialPart, indicator, mem_inter_iff, mem_preimage, hdir, hr,
    W_smul s b _ (inv_ne_zero hx), X_eq, pdf]
  split_ifs <;> simp_all only [mem_inter_iff, mem_preimage, X_eq,
    W_smul s b _ (inv_ne_zero hx), mul_zero, zero_mul, one_mul] <;> tauto

/-- The common normalizing factor is the mass of the full space, hence one. -/
theorem X_W_indep : IndepFun (X s b) (W s b) (standard (Index s)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro a t ha ht
  have hX := polar_rectangle s b ha MeasurableSet.univ
  have hW := polar_rectangle s b MeasurableSet.univ ht
  have h1 := polar_rectangle s b MeasurableSet.univ MeasurableSet.univ
  simp only [preimage_univ, inter_univ, univ_inter, measure_univ] at hX hW h1
  rw [polar_rectangle s b ha ht, hX, hW]
  have cancel (A B C D : ℝ≥0∞) (h : 1 = A * B) : C * D = A * D * (C * B) := by
    calc
      C * D = (A * B) * (C * D) := by rw [← h, one_mul]
      _ = _ := by ac_rfl
  exact cancel _ _ _ _ h1

theorem X_W_law :
    (standard (Index s)).map (fun x => (X s b x, W s b x)) =
      (chi s.n).prod (dirichlet (shape s)) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_X s b).aemeasurable
    (measurable_W s b).aemeasurable).mp (X_W_indep s b)
  rwa [X_law, W_law] at h

theorem dirichlet_prob (α : Fin k → ℝ) (hα : ∀ i, 0 < α i) :
    IsProbabilityMeasure (dirichlet α) := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) one_pos
  exact (Measure.isProbabilityMeasure_map_iff measurable_proportions.aemeasurable).mpr inferInstance

theorem dirichlet_simplex : ∀ᵐ w ∂dirichlet (shape s), (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := by
  let b := EuclideanSpace.basisFun (Index s) ℝ
  rw [← W_law s b]
  refine (ae_map_iff (measurable_W s b).aemeasurable ?_).mpr (W_simplex s b)
  rw [show {w : Fin k → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} =
    (⋂ i, {w | 0 < w i}) ∩ {w | ∑ i, w i = 1} by ext; simp]
  exact (MeasurableSet.iInter (fun i => measurableSet_lt measurable_const
    (measurable_pi_apply i))).inter (measurableSet_eq_fun
      (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const)

theorem recover_R : ∀ᵐ x ∂standard (Index s), ∀ i, X s b x * W s b x i = R s b i x := by
  filter_upwards [X_pos s b] with x hx i
  exact mul_div_cancel₀ _ hx.ne'

end HGM.Normal
