module
public import HGM.Examples.EllipticEvolution

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace HGM.Examples.Three

/-- Complete elliptic integral of the second kind in the parameter convention. -/
def E (m : ℝ) := ∫ u in (0:ℝ)..π/2, √(1 - m * sin u ^ 2)

private def timeOf (m : ℝ) := -log (1-m)

private theorem recoverParam {m : ℝ} (hm : m < 1) : Elliptic.m (timeOf m) = m := by
  simp [Elliptic.m, timeOf, exp_log (sub_pos.mpr hm)]

private theorem recoverK {m : ℝ} (hm : m < 1) : Elliptic.K (timeOf m) = K m := by
  rw [Elliptic.K_eq, recoverParam hm]
  simp only [EqualDensity.K, EqualDensity.kernel, K, kernel, one_div]

private theorem recoverE {m : ℝ} (hm : m < 1) : Elliptic.E (timeOf m) = E m := by
  simp only [Elliptic.E, Elliptic.q, recoverParam hm, E]

theorem KE_diff (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt K ((E m/(1-m)-K m)/(2*m)) m ∧
    HasDerivAt E ((E m-K m)/(2*m)) m := by
  have hp := sub_pos.mpr hm.2
  have ht : 0 < timeOf m := neg_pos.mpr (log_neg hp (sub_lt_self _ hm.1))
  have hd : HasDerivAt timeOf (1/(1-m)) m := by
    convert (((hasDerivAt_id' m).const_sub 1).log hp.ne').neg using 1
    · rfl
    ring
  have hk := (Elliptic.K_dot ht).comp m hd
  have he := (Elliptic.E_dot ht).comp m hd
  rw [recoverParam hm.2, recoverK hm.2, recoverE hm.2] at hk he
  have hn := hm.1
  constructor
  · convert hk.congr_of_eventuallyEq ((gt_mem_nhds hm.2).mono fun _ h =>
      (recoverK h).symm) using 1
    field_simp
  · convert he.congr_of_eventuallyEq ((gt_mem_nhds hm.2).mono fun _ h =>
      (recoverE h).symm) using 1
    field_simp

variable {x d L v : ℝ} {R : ℝ → ℝ}

theorem VJ_diff_elliptic (hx : 0 < x) (hr : 0 < R x) (hd : R x < d) (hl : d < L)
    (hv : HasDerivAt R v x) :
    let m := param d L (R x)
    let w := dm d L (R x) v / (2*m)
    HasDerivAt (V d L R) (k x L (R x) v * V d L R x +
      w*(J E d L R x/(1-m)-V d L R x)) x ∧
    HasDerivAt (J E d L R) (k x L (R x) v * J E d L R x +
      w*(J E d L R x-V d L R x)) x := by
  exact VJ_diff hx hr hd hl hv E (fun m hm => (KE_diff m hm).1) (fun m hm => (KE_diff m hm).2)

end HGM.Examples.Three
