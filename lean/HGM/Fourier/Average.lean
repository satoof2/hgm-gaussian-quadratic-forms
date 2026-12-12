module

public import HGM.Fourier.Decay
public import HGM.Direction.Identities

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter HGM.Normal
open scoped Topology
namespace HGM.Fourier
variable {k : ℕ} (S : Spectrum k) (e : OrthonormalBasis (Index S) ℝ (Space S))
  (s : ℝ) (i : Fin k)

def dirAverage (η : ℝ) :=
  (cumulative S i (s+η) - cumulative S i (s-η)) / (2*η)

include e in
theorem dirAverage_limit (hs : ∀ j, s ≠ S.lam j) :
    Tendsto (dirAverage S s i) (𝓝[>] 0) (𝓝 (deriv (cumulative S i) s)) := by
  have h := (cumulative_diff S e i (sub_ne_zero.mpr (hs i).symm)).hasDerivAt
  have a := h.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add s) (by simp)
  have b := h.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_sub s) (by simp)
  have t := (a.sub b).tendsto_slope_zero_right.div_const 2
  simp only [Pi.sub_apply,Function.comp_apply, zero_add, add_zero, sub_zero, sub_self, smul_eq_mul,
    mul_one, mul_neg, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  exact t.congr' (.of_forall fun η => by unfold dirAverage; ring)

include e in
theorem dirAverage_bound (hs : ∀ j, s ≠ S.lam j) :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η → ‖dirAverage S s i η‖ ≤ C := by
  obtain ⟨δ, hd, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((dirAverage_limit S e s i hs).norm.eventually (gt_mem_nhds (lt_add_one _)))
  let M := ∫ x, ‖g S i x‖
  refine ⟨max (‖deriv (cumulative S i) s‖+1) ((M+M)/(2*δ)), fun η hη => ?_⟩
  rcases lt_or_ge η δ with h|h
  · exact le_max_of_le_left (le_of_lt (hδ (show η ∈ Ioo 0 δ from ⟨hη,h⟩)))
  have hb (x : ℝ) : ‖cumulative S i x‖ ≤ M :=
    (norm_integral_le_integral_norm _).trans (setIntegral_le_integral (integrable_g S i).norm (ae_of_all _ fun _ => norm_nonneg _))
  apply le_max_of_le_right
  rw [dirAverage, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2*η)]
  exact div_le_div₀ (by unfold M; positivity)
    ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) (mul_pos (by norm_num) hd) (by gcongr)

private theorem radial_pos : ∀ᵐ r ∂chi S.n, 0 < r := by
  let b := EuclideanSpace.basisFun (Index S) ℝ
  rw [← X_law S b, ae_map_iff (measurable_X S b).aemeasurable measurableSet_Ioi]
  exact X_pos S b

theorem weighted_interval (a b : ℝ) :
    (weighted S e s i).real (Icc a b) =
      ∫ r, (r/2) * (∫ v in Icc (s-L₀ S*b/(r/2)) (s-L₀ S*a/(r/2)), g S i v ∂volume)
        ∂chi S.n := by
  let := chi_prob (n_pos S)
  let := dirichlet_prob _ (shape_pos S)
  have hw : Integrable (fun w => w i) (dirichlet (shape S)) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
    filter_upwards [dirichlet_simplex S] with w h
    rw [Real.norm_eq_abs, abs_of_pos (h.1 i), ← h.2]
    exact Finset.single_le_sum (fun j _ => (h.1 j).le) (Finset.mem_univ i)
  let E := {p : ℝ × (Fin k → ℝ) | (p.1/2)*(s-Z S p.2)/L₀ S ∈ Icc a b}
  have he : MeasurableSet E := (measurable_fst.div_const (2:ℝ) |>.mul
    (measurable_const.sub ((measurable_Z S).comp measurable_snd)) |>.div_const (L₀ S))
    measurableSet_Icc
  let f := fun p : ℝ × (Fin k → ℝ) => (p.1/2) * p.2 i
  have hf : Measurable f := by unfold f; fun_prop
  have h := integral_prod (E.indicator f) (((Direction.chi_int S).div_const 2 |>.mul_prod hw).indicator he)
  rw [← X_W_law S e, integral_map ((measurable_X S e).prodMk (measurable_W S e)).aemeasurable
    (hf.indicator he).aestronglyMeasurable] at h
  refine Eq.trans ?_ (h.trans ?_)
  · let F := (Icc a b).indicator (fun _ => (1:ℝ))
    have hm : Measurable F := measurable_const.indicator measurableSet_Icc
    rw [show (weighted S e s i).real (Icc a b) = ∫ y, F y ∂weighted S e s i by
      simp [F, integral_indicator measurableSet_Icc], weighted,
      integral_map (measurable_projection S e s).aemeasurable hm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        ((show Measurable (V S e i) by unfold V; exact measurable_const.mul (measurable_R S e i)).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [recover_R S e] with x hx
    have hb : B₀ S e x = X S e x / 2 := by simp [B₀, V, X, Finset.mul_sum, div_eq_mul_inv, mul_comm]
    simp only [ENNReal.toReal_ofReal (V_nonneg S e i x)]
    simp only [ smul_eq_mul, F, indicator, E,
      mem_ofPred_eq, projection, hb, D, Z_W, f, V, ← hx i]
    split <;> ring
  · apply integral_congr_ae
    filter_upwards [radial_pos S] with r hr
    rw [g_density S i measurableSet_Icc, ← integral_indicator (measurable_Z S measurableSet_Icc),
      ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    have hl := L₀_pos S
    have hp : 0 < r/2 := by positivity
    simp only [indicator, E, mem_ofPred_eq, mem_preimage, mem_Icc, f, mul_ite, mul_zero]
    congr 1
    apply propext
    rw [le_div_iff₀ hl, div_le_iff₀ hl, sub_le_comm, le_sub_comm, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem weighted_noAtoms : NullSingletonClass (weighted S e s i) := by
  constructor
  intro a
  have h := weighted_interval S e s i a a
  simp [measureReal_def] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

theorem scaled_interval {ε : ℝ} (hε : 0 < ε) :
    (weighted S e s i).real (Icc (-ε) ε) / (2*ε) =
      L₀ S * ∫ r, dirAverage S s i (L₀ S*ε/(r/2)) ∂chi S.n := by
  rw [weighted_interval, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [radial_pos S] with r hr
  have hl := L₀_pos S
  have hp : 0 < L₀ S*ε/(r/2) := by positivity
  rw [dirAverage, cumulative, cumulative, intervalIntegral.integral_Iic_sub_Iic
    (integrable_g S i).integrableOn (integrable_g S i).integrableOn,
    intervalIntegral.integral_of_le (by linarith), mul_neg, neg_div, sub_neg_eq_add,
    integral_Icc_eq_integral_Ioc]
  field_simp


theorem weighted_limit (hs : ∀ j, s ≠ S.lam j) :
    Tendsto (fun ε : ℝ => (weighted S e s i).real (Icc (-ε) ε) / (2*ε))
      (𝓝[>] 0) (𝓝 (L₀ S * deriv (cumulative S i) s)) := by
  let := chi_prob (n_pos S)
  obtain ⟨C,hC⟩ := dirAverage_bound S e s i hs
  have hl := L₀_pos S
  have h : Tendsto (fun ε : ℝ => ∫ r, dirAverage S s i (L₀ S*ε/(r/2)) ∂chi S.n)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, deriv (cumulative S i) s ∂chi S.n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const _) ?_
    · refine .of_forall fun ε => Measurable.aestronglyMeasurable ?_
      have hm := (cumulative_cont S i).measurable
      unfold dirAverage
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [radial_pos S] with r hr
      exact hC _ (by positivity)
    · filter_upwards [radial_pos S] with r hr
      apply (dirAverage_limit S e s i hs).comp
        (show Tendsto (fun ε : ℝ => L₀ S*ε/(r/2)) (𝓝[>] 0) (𝓝[>] 0) from ?_)
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using! ((tendsto_const_nhds (x := L₀ S)).mul
          (tendsto_id.mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0))).div_const (r/2)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact show 0 < L₀ S*ε/(r/2) by positivity
  simp [measureReal_def] at h
  apply (h.const_mul (L₀ S)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (scaled_interval S e s i hε).symm

end HGM.Fourier
