module
public import HGM.AnalyticSeries

@[expose] public section
noncomputable section
open ContinuousMultilinearMap Filter Topology Set Metric
open scoped ENNReal NNReal
namespace HGM.AnalyticSystem
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 1200000

private theorem cauchy {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {L : ℕ → F →L[ℝ] G} {u : ℕ → F} {l : F →L[ℝ] G} {v : F}
    (hl : HasSum L l) (hu : HasSum u v)
    (hl' : Summable fun i => ‖L i‖) (hu' : Summable fun j => ‖u j‖) :
    HasSum (fun n : ℕ => ∑ ij : ↥(Finset.antidiagonal n), L ij.val.1 (u ij.val.2)) (l v) := by
  let g := fun ij : ℕ × ℕ => L ij.1 (u ij.2)
  have hg : Summable g := Summable.of_norm_bounded
    (hl'.mul_of_nonneg hu' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    (fun ij => (L ij.1).le_opNorm _)
  have hs : HasSum g (l v) := by
    have h := hg.hasSum.prod_fiberwise (g := fun i => L i v) (fun i => (L i).hasSum hu)
    exact h.unique ((ContinuousLinearMap.apply ℝ G v).hasSum hl) ▸ hg.hasSum
  have h := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hs
  exact h.sigma fun _ => hasSum_fintype _

variable [CompleteSpace F]
  {a : Expansion (E := E) (F →L[ℝ] E →L[ℝ] F)} {v : F}
  {A : E → F →L[ℝ] E →L[ℝ] F} {x : E} {r : ℝ≥0∞}

private theorem radial (ha : HasFPowerSeriesOnBall A a x r) {y : E}
    (hy : y ∈ eball (0 : E) r) (hz : y ∈ eball (0 : E) (series a v).radius) :
    fderiv ℝ (series a v).sum y y = A (x + y) ((series a v).sum y) y := by
  have hp := (series a v).hasFPowerSeriesOnBall (series_radius a v ha.radius_pos)
  have hd := (ContinuousLinearMap.apply ℝ F y).hasSum (hp.fderiv.hasSum hz)
  have hm := (ContinuousLinearMap.apply ℝ F y).hasSum
    (cauchy (ha.hasSum hy) ((series a v).hasSum hz)
      (FormalMultilinearSeries.summable_norm_apply a (eball_subset_eball ha.r_le hy))
      ((series a v).summable_norm_apply hz))
  simp only [ContinuousLinearMap.apply_apply, FormalMultilinearSeries.derivSeries_apply_diag,
    zero_add, diag] at hd
  simp only [_root_.map_sum, ContinuousLinearMap.apply_apply] at hm
  exact hd.unique hm

private theorem line_deriv (ha : HasFPowerSeriesOnBall A a x r) (y : E) (t : ℝ)
    (hy : t • y ∈ eball (0 : E) r) (hz : t • y ∈ eball (0 : E) (series a v).radius) :
    HasDerivAt (fun u : ℝ => (series a v).sum (u • y))
      (A (x + t • y) ((series a v).sum (t • y)) y) t := by
  have hp := (series a v).hasFPowerSeriesOnBall (series_radius a v ha.radius_pos)
  have de : fderiv ℝ (series a v).sum (t • y) y =
      A (x + t • y) ((series a v).sum (t • y)) y := by
    by_cases ht : t = 0
    · subst t
      rw [zero_smul, add_zero, hp.hasFPowerSeriesAt.hasFDerivAt.fderiv,
        continuousMultilinearCurryFin1_apply]
      have h := diag a v 0 y
      rw [Finset.sum_coe_sort _ (fun ij : ℕ × ℕ =>
        a ij.1 (fun _ => y) (series a v ij.2 (fun _ => y)) y)] at h
      rw [show Fin.snoc (0 : Fin 0 → E) y = (fun _ : Fin 1 => y) by
        ext i; fin_cases i; rfl]
      simpa only [zero_add, one_smul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        ha.coeff_zero, hp.coeff_zero] using h
    · have h := radial ha hy hz
      rw [map_smul, map_smul] at h
      simpa only [inv_smul_smul₀ ht] using congrArg (fun z => t⁻¹ • z) h
  rw [← de]
  have h : HasDerivAt (fun u : ℝ => u • y) y t := by
    simpa using (hasDerivAt_id' t).smul_const y
  exact (hp.analyticAt_of_mem hz).differentiableAt.hasFDerivAt.comp_hasDerivAt t h

/-- Local analytic regularity of a homogeneous linear differential system.
The power series is built from the initial value and agrees with the given
solution by uniqueness on each segment, without a flatness assumption. -/
theorem analyticAt {f : E → F} (ha : AnalyticAt ℝ A x)
    (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt f (A y (f y)) y) : AnalyticAt ℝ f x := by
  obtain ⟨a,r,ha⟩ := ha
  let p := series a (f x)
  have hp := p.hasFPowerSeriesOnBall (series_radius a (f x) ha.radius_pos)
  have hs : AnalyticAt ℝ p.sum (x - x) := by rw [sub_self]; exact hp.analyticAt
  apply (hs.comp (f := fun y => y - x) (analyticAt_id.fun_sub analyticAt_const)).congr
  have hh : ∀ᶠ y in 𝓝 (0:E), HasFDerivAt f (A (x+y) (f (x+y))) (x+y) :=
    (show ContinuousAt (fun y : E => x+y) 0 from continuousAt_const.add continuousAt_id).eventually
      (by simpa using hd)
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (hh.and
    ((Filter.eventually_mem_set.mpr (eball_mem_nhds 0 ha.r_pos)).and
      (Filter.eventually_mem_set.mpr (eball_mem_nhds 0 hp.r_pos))))
  filter_upwards [ball_mem_nhds x hδ] with z hz
  let y := z - x
  have hy : y ∈ ball (0:E) δ := by
    rw [mem_ball, dist_zero_right]; exact (dist_eq_norm z x) ▸ mem_ball.mp hz
  have seg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • y ∈ ball (0:E) δ := by
    simpa using (convex_ball (0:E) δ) (mem_ball_self hδ) hy
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let L := fun t : ℝ => (ContinuousLinearMap.apply ℝ F y).comp (A (x+t • y))
  have hc : ContinuousOn L (Icc (0:ℝ) 1) := by
    apply continuousOn_const.clm_comp
    intro t ht
    have he : x + t • y ∈ eball x r := by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using (H (mem_ball.mp (seg t ht))).2.1
    exact ((ha.analyticAt_of_mem he).continuousAt.comp (f := fun u : ℝ => x+u • y) (x := t)
      (show ContinuousAt (fun t : ℝ => x+t • y) t by fun_prop)).continuousWithinAt
  have h₁ : Transport.Solves L (Icc (0:ℝ) 1) (fun t => p.sum (t • y)) := by
    intro t ht
    have he := H (mem_ball.mp (seg t ht))
    exact (line_deriv ha y t he.2.1 he.2.2).hasDerivWithinAt
  have h₂ : Transport.Solves L (Icc (0:ℝ) 1) (fun t => f (x+t • y)) := by
    intro t ht
    have ht' : HasDerivAt (fun u : ℝ => x+u • y) y t := by
      simpa using ((hasDerivAt_id' t).smul_const y).const_add x
    exact ((H (mem_ball.mp (seg t ht))).1.comp_hasDerivAt t ht').hasDerivWithinAt
  have h0 : p.sum 0 = f x := by
    rw [← hp.coeff_zero 0]
    unfold p series
    rw [coeff]
    rfl
  have e := Transport.unique hc (left_mem_Icc.mpr zero_le_one) h₁ h₂
    (by simp [h0]) (right_mem_Icc.mpr zero_le_one)
  simpa only [Function.comp_apply, one_smul, y, add_sub_cancel] using e

end HGM.AnalyticSystem
