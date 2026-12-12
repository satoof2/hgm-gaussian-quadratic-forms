module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open MeasureTheory Real Filter Set Topology
noncomputable section

namespace HGM.ChiSq

variable {m : ℕ} {u du : ℝ → ℝ} {C : ℝ}

def density (m : ℕ) := ProbabilityTheory.gammaPDFReal (m / 2) (1 / 2)

private def coeff (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((m : ℝ) / 2) / Gamma (m / 2)

private lemma weighted {r : ℝ} (hr : 0 < r) :
    r * density m r = coeff m * (r ^ ((m : ℝ) / 2) * exp (-(1/2) * r)) := by
  unfold density ProbabilityTheory.gammaPDFReal coeff
  rw [ite_eq_left hr.le, rpow_sub_one hr.ne', neg_mul]
  rw [← mul_assoc r, mul_left_comm r, mul_div_cancel₀ _ hr.ne', mul_assoc]

theorem hasDerivAt_twice_weighted {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => 2 * (x * density m x)) ((m - r) * density m r) r := by
  have h := (((Real.hasDerivAt_rpow_const (p := (m : ℝ)/2) (Or.inl hr.ne')).mul
    ((hasDerivAt_id' r).const_mul (-(1/2))).exp).const_mul (coeff m)).const_mul 2
  refine HasDerivAt.congr_of_eventuallyEq ?_ (show (fun x => 2 * (x * density m x)) =ᶠ[𝓝 r]
    (fun x => 2 * (coeff m * (x ^ ((m : ℝ)/2) * exp (-(1/2) * x)))) from
      (lt_mem_nhds hr).mono fun x hx => congrArg (2 * ·) (weighted hx))
  convert h using 1
  unfold density ProbabilityTheory.gammaPDFReal coeff
  rw [ite_eq_left hr.le, rpow_sub_one hr.ne', neg_mul]
  field_simp
  ring

private lemma kernel {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => coeff m * (x ^ s * exp (-(1/2) * x))) (Ioi 0) := by
  simpa only [rpow_one] using!
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs (show (0:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1/2 by norm_num)).const_mul (coeff m)

theorem integrable_density (hm : 1 ≤ m) : IntegrableOn (density m) (Ioi 0) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  refine (kernel (m := m) (s := (m:ℝ)/2 - 1) (by linarith)).congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp only [density, ProbabilityTheory.gammaPDFReal, ite_eq_left ((mem_Ioi.mp hx).le), coeff, neg_mul,
    mul_assoc]

theorem integrable_weighted (m : ℕ) :
    IntegrableOn (fun x => x * density m x) (Ioi 0) := by
  refine (kernel (m := m) (s := (m:ℝ)/2) (by linarith [Nat.cast_nonneg (α := ℝ) m])).congr_fun ?_ measurableSet_Ioi
  exact fun _ hx => (weighted hx).symm

theorem boundary (hm : 1 ≤ m) (hu : ∀ x > 0, ‖u x‖ ≤ C) :
    Tendsto (fun x => x * density m x * u x) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => x * density m x * u x) atTop (𝓝 0) := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ)/2 := by positivity
  have aux (l : Filter ℝ) (hl : ∀ᶠ x in l, 0 < x)
      (ht : Tendsto (fun x => x ^ ((m:ℝ)/2) * exp (-(1/2) * x)) l (𝓝 0)) :
      Tendsto (fun x => x * density m x * u x) l (𝓝 0) := by
    have hw : Tendsto (fun x => x * density m x) l (𝓝 0) := by
      apply Tendsto.congr' (hl.mono fun x hx => (weighted (m := m) hx).symm)
      simpa using ht.const_mul (coeff m)
    exact hw.zero_mul_isBoundedUnder_le ⟨C, hl.mono fun x hx => hu x hx⟩
  refine ⟨aux _ self_mem_nhdsWithin ?_, aux _ (eventually_gt_atTop 0)
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num))⟩
  have hc := (Real.continuous_rpow_const hp.le).mul
    ((continuous_const (y := -(1/2 : ℝ))).mul continuous_id').rexp
  simpa [ContinuousWithinAt, zero_rpow hp.ne'] using! hc.continuousWithinAt (x := 0) (s := Ioi 0)

theorem integrable_test (hm : 1 ≤ m) (hc : ContinuousOn u (Ioi 0))
    (hu : ∀ x > 0, ‖u x‖ ≤ C) :
    IntegrableOn (fun x => density m x * u x) (Ioi 0) ∧
    IntegrableOn (fun x => x * density m x * u x) (Ioi 0) := by
  have hb : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ‖u x‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioi).mono hu
  have hmeas := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  constructor
  · simpa only [mul_comm (u _)] using! (integrable_density hm).integrable.bdd_mul hmeas hb
  · simpa only [mul_comm (u _)] using! (integrable_weighted m).integrable.bdd_mul hmeas hb

/-- Chi-square integration by parts, with expectations written as density integrals. -/
theorem ibp {D : ℝ} (hm : 1 ≤ m) (hd : ∀ x > 0, HasDerivAt u (du x) x)
    (hc : ContinuousOn du (Ioi 0)) (hu : ∀ x > 0, ‖u x‖ ≤ C) (hdub : ∀ x > 0, ‖du x‖ ≤ D) :
    (∫ x in Ioi (0:ℝ), (x - m) * density m x * u x) =
      2 * ∫ x in Ioi (0:ℝ), x * density m x * du x := by
  obtain ⟨h₀, htop⟩ := boundary hm hu
  obtain ⟨hi, hj⟩ := integrable_test hm
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hu
  have hk := (integrable_test hm hc hdub).2
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x => 2 * (x * density m x)) (u' := fun x => (m - x) * density m x)
    (v := u) (v' := du) (a := 0) (a' := 0) (b' := 0)
    (fun _ hx => hasDerivAt_twice_weighted hx) hd
    (by simpa only [Pi.mul_def, mul_assoc] using! hk.const_mul 2)
    (by simpa only [Pi.mul_def, Pi.sub_apply, sub_mul, mul_assoc] using!
      (hi.const_mul (m:ℝ)).sub hj)
    (by simpa only [Pi.mul_def, mul_assoc, mul_zero] using h₀.const_mul 2)
    (by simpa only [Pi.mul_def, mul_assoc, mul_zero] using htop.const_mul 2)
  rw [sub_zero, zero_sub, ← integral_neg] at h
  rw [← integral_const_mul]
  simpa only [mul_assoc, ← neg_mul, neg_sub] using h.symm

end HGM.ChiSq
