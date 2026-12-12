module
public import HGM.P1.Residual
public import HGM.P1.LowerBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Interval Topology Matrix.Norms.L2Operator
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} {p : Ray s} {W r : ℝ → Vec k} {T ε τ : ℝ}

/-- Local hypotheses on the segment ending before the singularity. -/
structure IntegrableForcedSolution (p : Ray s) (W r : ℝ → Vec k) (T : ℝ) : Prop where
  stop : T ∈ time p
  integrable : IntervalIntegrable r volume 0 T
  ac : AbsolutelyContinuousOnInterval W 0 T
  ode : ∀ᵐ q : ℝ, q ∈ Icc 0 T → HasDerivAt W (op (C p q) (W q) + r q) q

theorem integrable_kernel (p : Ray s) (hr : IntervalIntegrable r volume 0 T) :
    IntervalIntegrable (fun q => exp (γ p * (T-q)) * ‖r q‖) volume 0 T :=
  hr.norm.continuousOn_mul (by fun_prop)

private theorem norm_rate {q d : ℝ} (hq : q ∈ time p)
    (hw : HasDerivAt W (op (C p q) (W q) + r q) q)
    (hn : HasDerivAt (fun y => ‖W y‖) d q) :
    d ≤ γ p * ‖W q‖ + ‖r q‖ := by
  rcases (norm_nonneg (W q)).eq_or_lt with hz | hp
  · have hm : IsLocalMin (fun y => ‖W y‖) q :=
      Eventually.of_forall fun y => hz.symm.trans_le (norm_nonneg _)
    rw [hm.hasDerivAt_eq_zero hn, ← hz, mul_zero, zero_add]
    exact norm_nonneg _
  have he := hw.norm_sq.unique (hn.pow 2)
  simp only [inner_add_right, Nat.reduceSub, pow_one, Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [he, inner_C_le p hq (W q), real_inner_le_norm (W q) (r q)]

theorem IntegrableForcedSolution.residual_bound (h : IntegrableForcedSolution p W r T) :
    ‖W T‖ ≤ exp (γ p * T) * ‖W 0‖ + contribution p r T := by
  let E := fun q => exp (γ p * (T-q))
  let N := fun q => ‖W q‖
  have he : AbsolutelyContinuousOnInterval E 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold E; fun_prop)
  have hn : AbsolutelyContinuousOnInterval N 0 T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h.ac
  have hf := he.mul hn
  have hi := intervalIntegral.integral_mono_ae_restrict h.stop.1
    hf.boundedVariationOn.intervalIntegrable_deriv (integrable_kernel p h.integrable) (by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [h.ode, hn.ae_differentiableAt] with q hw hd
      intro hq
      have dn := (hd (by rwa [uIcc_of_le h.stop.1])).hasDerivAt
      have de : HasDerivAt E (E q * (γ p * -1)) q :=
        (((hasDerivAt_id' q).const_sub T).const_mul (γ p)).exp
      have hr := norm_rate (p := p) (r := r) ⟨hq.1, hq.2.trans_lt h.stop.2⟩ (hw hq) dn
      change deriv (E * N) q ≤ E q * ‖r q‖
      rw [(de.mul dn).deriv]
      change deriv N q ≤ γ p * N q + ‖r q‖ at hr
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ E q from (exp_pos _).le)])
  rw [hf.integral_deriv_eq_sub, sub_le_iff_le_add'] at hi
  simpa [E, N, contribution, sub_le_iff_le_add, Pi.mul_apply] using hi

theorem IntegrableForcedSolution.residual_budget (h : IntegrableForcedSolution p W r T)
    (h0 : ‖W 0‖ ≤ ε) :
    ‖W T‖ ≤ exp (γ p * T) * ε + contribution p r T :=
  h.residual_bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left h0 (exp_pos _).le) _)

theorem ForcedSolution.toIntegrable (h : ForcedSolution p W r) (ht : T ∈ time p) :
    IntegrableForcedSolution p W r T := by
  have sub : uIcc 0 T ⊆ time p := by
    rw [uIcc_of_le ht.1]
    exact fun _ hq => ⟨hq.1, hq.2.trans_lt ht.2⟩
  refine ⟨ht, (h.continuous.mono sub).intervalIntegrable, ?_, ?_⟩
  · have hw : ContinuousOn W (time p) := fun q hq => (h.ode q hq).continuousWithinAt
    have hop : Continuous (op (k := k)) :=
      (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    have hd : ContinuousOn (fun q => op (C p q) (W q) + r q) (time p) :=
      ((hop.comp_continuousOn (continuousOn_C p)).clm_apply hw).add h.continuous
    obtain ⟨B, hb⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hd.mono sub)
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := B.toNNReal)
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun q => op (C p q) (W q) + r q) (fun q hq => (h.ode q (sub hq)).mono sub)
    intro q hq
    exact NNReal.coe_le_coe.mp ((hb q hq).trans (Real.le_coe_toNNReal B))
  · filter_upwards [volume.ae_ne 0] with q hne
    intro hq
    have hlt := hq.2.trans_lt ht.2
    exact (h.ode q ⟨hq.1, hlt⟩).hasDerivAt
      (Ico_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hne)) hlt)

theorem ForcedSolution.recover_budget (h : ForcedSolution p W r) (ht : T ∈ time p)
    (h0 : ‖W 0‖ ≤ ε) :
    ‖W T‖ ≤ exp (γ p * T) * ε + contribution p r T :=
  (h.toIntegrable ht).residual_budget h0

/-- One budget at T suffices throughout the segment, including for L¹ forcing. -/
theorem IntegrableForcedSolution.uniform_budget (h : IntegrableForcedSolution p W r T)
    (h0 : ‖W 0‖ ≤ ε) (budget : exp (γ p * T) * ε + contribution p r T ≤ τ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖W t‖ ≤ τ := by
  have sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le h.stop.1]
    exact Icc_subset_Icc_right ht.2
  have localSol : IntegrableForcedSolution p W r t := by
    refine ⟨⟨ht.1, ht.2.trans_lt h.stop.2⟩, h.integrable.mono_set sub, h.ac.mono sub, ?_⟩
    filter_upwards [h.ode] with q hq using fun ha => hq (Icc_subset_Icc_right ht.2 ha)
  refine (localSol.residual_budget h0).trans (le_trans (add_le_add ?_ ?_) budget)
  · exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (gamma_pos p).le))
      ((norm_nonneg _).trans h0)
  · have hi := integrable_kernel p h.integrable
    refine (intervalIntegral.integral_mono_on ht.1 (integrable_kernel p localSol.integrable)
      (hi.mono_set sub) ?_).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ hi)
    · intro q _
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) (gamma_pos p).le))
        (norm_nonneg _)
    · exact Eventually.of_forall fun q => mul_nonneg (exp_pos _).le (norm_nonneg _)

end HGM.P1
