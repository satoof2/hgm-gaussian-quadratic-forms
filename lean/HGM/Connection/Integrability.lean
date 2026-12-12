module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral
public import HGM.Connection.Frobenius
public import HGM.Transport.Fundamental
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix
namespace HGM.Connection.Frobenius

variable {k : ℕ} (s : Spectrum k) (j : Fin k) (σ : ℝ)

private def fieldAt (t : ℝ) := σ • mat (A s j (σ*t))

private theorem field_cont (hσ : σ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt (fieldAt s j σ) t := by
  let F : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] (Vec k →L[ℝ] Vec k) :=
    { toFun := mat
      map_add' := by intro M N; ext x i; exact congrFun (Matrix.add_mulVec M N x) i
      map_smul' := by intro r M; ext x i; exact congrFun (Matrix.smul_mulVec r M x) i }
  filter_upwards [self_mem_nhdsWithin, (regular s j σ).filter_mono nhdsWithin_le_nhds]
    with t (ht : 0 < t) h
  have ha : ContinuousAt (fun u => A s j (σ*u)) t := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro l
    simp only [A, split_entry]
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    by_cases hi : i = j
    · subst i
      simpa using! mul_ne_zero hσ ht.ne'
    exact h i hi
  exact (F.continuous_of_finiteDimensional.continuousAt.comp ha).const_smul σ

/-- A single coefficient vector works on a whole punctured one-sided neighborhood. -/
theorem expansion (hj : Internal j) (hσ : σ ≠ 0) {f : ℝ → Vec k}
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (σ • (A s j (σ*t) *ᵥ f t)) t) :
    ∃ c : Fin k → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), f t = ∑ i, c i • sol s j σ i t := by
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((fundamental s j σ hj hσ).and (hf.and (field_cont s j σ hσ)))
  change 0 < r at hr
  let x := r/2
  have hx : x ∈ Ioo 0 r := ⟨by unfold x; linarith, by unfold x; linarith⟩
  let : Nonempty (Fin k) := ⟨j⟩
  let B := basisOfLinearIndependentOfCardEqFinrank (H hx).1.1 (by simp [Vec])
  let c := fun i => B.repr (f x) i
  let g := fun t => ∑ i, c i • sol s j σ i t
  have he : f x = g x := by
    simpa only [g, c, B, coe_basisOfLinearIndependentOfCardEqFinrank] using
      (B.sum_repr (f x)).symm
  refine ⟨c, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have sub : Icc (min x t) (max x t) ⊆ Ioo 0 r := fun y hy =>
    ⟨(lt_min hx.1 ht.1).trans_le hy.1, hy.2.trans_lt (max_lt hx.2 ht.2)⟩
  have cont : ContinuousOn (fieldAt s j σ) (Icc (min x t) (max x t)) :=
    fun _ hy => (H (sub hy)).2.2.continuousWithinAt
  have dg : Transport.Solves (fieldAt s j σ) (Icc (min x t) (max x t)) g := by
    intro y hy
    unfold g
    rw [map_sum]
    simp only [map_smul]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((H (sub hy)).1.2 i).const_smul (c i)).hasDerivWithinAt
  exact Transport.unique cont ⟨min_le_left _ _, le_max_left _ _⟩
    (fun _ hy => (H (sub hy)).2.1.hasDerivWithinAt) dg he
    (show t ∈ Icc (min x t) (max x t) from ⟨min_le_right _ _, le_max_right _ _⟩)

theorem sol_bound (hj : Internal j) (i : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ‖sol s j σ i t‖ ≤ C * (1 + |Real.log t|) := by
  let C := ‖a s j σ i 0‖ + ‖b s j σ i 0‖ + 1
  obtain ⟨ha,hb⟩ := at_zero s j σ hj i
  refine ⟨C, by unfold C; positivity, ?_⟩
  have ha' : ∀ᶠ t in 𝓝 (0:ℝ), ‖a s j σ i t‖ < C :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by unfold C; linarith [norm_nonneg (b s j σ i 0)]))
  have hb' : ∀ᶠ t in 𝓝 (0:ℝ), ‖b s j σ i t‖ < C :=
    hb.continuousAt.norm.eventually (gt_mem_nhds (by unfold C; linarith [norm_nonneg (a s j σ i 0)]))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
    (ha'.and hb').filter_mono nhdsWithin_le_nhds] with t (ht : 0 < t) ht' h
  have hp : 0 ≤ power s j i := by unfold power; split; exact rho_nonneg s j hj; exact le_rfl
  change ‖t ^ power s j i • (a s j σ i t + Real.log t • b s j σ i t)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.le ht'.2.le hp)).trans
    ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_add, mul_one, mul_comm C]
  exact add_le_add h.1.le (mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _))

theorem log_bound (hj : Internal j) (hσ : σ ≠ 0) {f : ℝ → Vec k}
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (σ • (A s j (σ*t) *ᵥ f t)) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f t‖ ≤ C * (1 + |Real.log t|) := by
  obtain ⟨c,hc⟩ := expansion s j σ hj hσ hf
  choose C hC hb using sol_bound s j σ hj
  refine ⟨∑ i, ‖c i‖ * C i, Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hC i), ?_⟩
  filter_upwards [hc, eventually_all.mpr hb] with t ht h
  rw [ht, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem local_integrable (hj : Internal j) (hσ : σ ≠ 0) {f : ℝ → Vec k}
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (σ • (A s j (σ*t) *ᵥ f t)) t) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn f (Ioo 0 r) := by
  obtain ⟨C,_,hb⟩ := log_bound s j σ hj hσ hf
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.and hb)
  have hc : ContinuousOn f (Ioo 0 r) := fun _ ht => (H ht).1.continuousAt.continuousWithinAt
  have hl : IntegrableOn Real.log (Ioo 0 r) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr)).mp
      intervalIntegral.intervalIntegrable_log').mono_set Ioo_subset_Ioc_self
  refine ⟨r,hr, Integrable.mono' (((integrable_const (1:ℝ)).add hl.norm).const_mul C)
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (H ht).2

/-- Return to the signed coordinate u. No matching condition at zero is required. -/
theorem both_sides (hj : Internal j) {f : ℝ → Vec k}
    (hf : ∀ᶠ u in 𝓝[≠] (0:ℝ), HasDerivAt f (A s j u *ᵥ f u) u) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn f (Ioo (-r) r) := by
  have right : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f ((1:ℝ) • (A s j (1*t) *ᵥ f t)) t := by
    simpa using! hf.filter_mono (nhdsGT_le_nhdsNE 0)
  have neg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using! (continuous_neg.continuousAt (x := (0:ℝ))).continuousWithinAt
        (s := Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact neg_ne_zero.mpr ht.ne'
  have left : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (fun x => f (-x))
      ((-1:ℝ) • (A s j (-1*t) *ᵥ f (-t))) t := by
    filter_upwards [neg.eventually hf] with t ht
    simpa [Function.comp_def] using! ht.scomp t (hasDerivAt_id' t).neg
  obtain ⟨a,ha,h₁⟩ := local_integrable s j 1 hj one_ne_zero right
  obtain ⟨b,hb,h₂⟩ := local_integrable s j (-1) hj (by norm_num) left
  have hl : IntegrableOn f (Ioo (-b) 0) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mp
    have h := ((integrable_indicator_iff measurableSet_Ioo).mpr h₂).comp_neg
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [indicator, neg_lt, and_comm]
  refine ⟨min a b, lt_min ha hb, ?_⟩
  have h0 : IntegrableOn f ({0} : Set ℝ) := by simp [integrableOn_singleton_iff]
  apply ((hl.union h0).union h₁).mono_set
  intro x hx
  rcases lt_trichotomy x 0 with h|h|h
  · exact .inl (.inl ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hx.1,h⟩)
  · exact .inl (.inr h)
  · exact .inr ⟨h,hx.2.trans_le (min_le_left _ _)⟩

end HGM.Connection.Frobenius
