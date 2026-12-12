module

public import HGM.Direction.Identities

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace HGM.Connection
open Normal Normal.Direction
variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))
variable (i : Fin k) {x y : ℝ}

/-- The S kernel before multiplication by the direction density. -/
private def kernel (x r t : ℝ) :=
  (Ioi (r/x)).indicator (fun a => q s (r/a) / a) t

private theorem meas (x r : ℝ) : Measurable (kernel s x r) := by
  have hd : Measurable (fun t : ℝ => r/t) := measurable_const.div measurable_id
  exact ((hd.mul ((measurable_gammaPDFReal _ _).comp hd)).div measurable_id).indicator
    measurableSet_Ioi

private theorem reprS (hx : 0 < x) (hy : 0 < y) :
    (moments s b).S i x y = ∫ t in band s, g s i t * kernel s x y t := by
  rw [S_integral s b i hx hy, extend_integral s i (meas s x y),
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  simp only [kernel, indicator, q, mul_ite, mul_zero, div_eq_mul_inv, pow_two, mul_inv_rev]
  split <;> ring

private def weight (p : ℝ × ℝ) := q s (p.1/p.2) / p.2

private theorem weight_cont {p : ℝ × ℝ} (hp : 0 < p.1) (ht : 0 < p.2) :
    ContinuousAt (weight s) p :=
  ((q_cont s (div_pos hp ht)).comp (f := fun a : ℝ × ℝ => a.1/a.2) (x := p)
    (continuousAt_fst.div continuousAt_snd ht.ne')).div continuousAt_snd ht.ne'

theorem S_cont (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt ((moments s b).S i x) y := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := y/2) (b := y+1)).prod
    (show IsCompact (band s) from isCompact_Icc)).exists_bound_of_continuousOn
    (f := weight s) (fun p hp => (weight_cont s ((half_pos hy).trans_le hp.1.1)
      ((lo_pos s).trans_le hp.2.1)).continuousWithinAt)
  have eq : (moments s b).S i x =ᶠ[𝓝 y]
      fun r => ∫ t in band s, g s i t * kernel s x r t := by
    filter_upwards [lt_mem_nhds hy] with r hr using reprS s b i hx hr
  refine ContinuousAt.congr ?_ eq.symm
  refine continuousAt_of_dominated (F := fun r t => g s i t * kernel s x r t)
    (Eventually.of_forall fun r => ((measurable_g s i).mul (meas s x r)).aestronglyMeasurable)
    ?_ ((integrable_g s i).norm.mul_const |C|).integrableOn ?_
  · filter_upwards [Icc_mem_nhds (half_lt_self hy) (by linarith : y < y+1)] with r hr
    filter_upwards [ae_restrict_mem (show MeasurableSet (band s) from measurableSet_Icc)] with t ht
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold kernel
    by_cases h : t ∈ Ioi (r/x)
    · rw [indicator_of_mem h]
      exact (hC (r,t) ⟨hr,ht⟩).trans (le_abs_self _)
    · rw [indicator_of_notMem h, norm_zero]
      exact abs_nonneg _
  · filter_upwards [ae_restrict_mem (show MeasurableSet (band s) from measurableSet_Icc),
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ y/x by simp [ae_iff])] with t ht hn
    apply continuousAt_const.mul
    have hd : ContinuousAt (fun r => r/x) y := continuousAt_id.div_const _
    rcases lt_or_gt_of_ne hn with h|h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hd.eventually (lt_mem_nhds h)] with r hr
      exact (indicator_of_notMem (show t ∉ Ioi (r/x) from not_lt.mpr hr.le) _).symm
    · have hw : ContinuousAt (fun r => weight s (r,t)) y :=
        (weight_cont s (p := (y,t)) hy ((lo_pos s).trans_le ht.1)).comp (f := fun r => (r,t)) (x := y)
          (continuousAt_id.prodMk continuousAt_const)
      refine hw.congr ?_
      filter_upwards [hd.eventually (gt_mem_nhds h)] with r hr
      exact (indicator_of_mem (show t ∈ Ioi (r/x) from hr) _).symm

theorem T_cont (hx : 0 < x) : Continuous ((moments s b).T i x) := by
  rw [show (moments s b).T i x = _ from funext (T_factor (s := s) b i hx)]
  exact continuous_const.mul ((cumulative_cont s i).comp (continuous_id.div_const x))

/-- Probability solution in the local coordinate of T4, including u = 0. -/
def traceFTS (x : ℝ) (j : Fin k) (u : ℝ) :=
  let r := x * (s.lam j + u)
  ((moments s b).F x r, (moments s b).T i x r, (moments s b).S i x r)

theorem boundary (hx : 0 < x) (j : Fin k) :
    ContinuousAt (traceFTS s b i x j) 0 := by
  have hf :=
    (continuous_F s b).comp (show Continuous (fun r : ℝ => (x,r)) from continuous_const.prodMk continuous_id')
  have hp : 0 < x * (s.lam j + 0) := by simpa using! mul_pos hx (s.pos j)
  have hr : Continuous (fun u : ℝ => x * (s.lam j + u)) := by fun_prop
  have h := (hf.continuousAt.prodMk ((T_cont s b i hx).continuousAt.prodMk
    (S_cont s b i hx hp))).comp (f := fun u => x * (s.lam j + u)) (x := 0) hr.continuousAt
  exact h

theorem both_limits (hx : 0 < x) (j : Fin k) :
    Tendsto (traceFTS s b i x j) (𝓝[<] 0) (𝓝 (traceFTS s b i x j 0)) ∧
    Tendsto (traceFTS s b i x j) (𝓝[>] 0) (𝓝 (traceFTS s b i x j 0)) :=
  ⟨(boundary s b i hx j).continuousWithinAt, (boundary s b i hx j).continuousWithinAt⟩

end HGM.Connection
