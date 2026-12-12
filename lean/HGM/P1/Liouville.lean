module

public import HGM.P1.Setup
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Set
open scoped Matrix.Norms.L2Operator Interval

namespace HGM.P1
variable {k : ℕ}

theorem det_differentiable : Differentiable ℝ (fun M : Mat k => M.det) := by
  simp_rw [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.mul (differentiable_const _)
  suffices ∀ s : Finset (Fin k), Differentiable ℝ (fun M : Mat k => ∏ i ∈ s, M (σ i) i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.differentiable.mul ih

theorem det_identity_line (A : Mat k) :
    HasDerivAt (fun r : ℝ => (1 + r • A).det) A.trace 0 := by
  let q : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX
  rw [show (fun r : ℝ => (1 + r • A).det) =
      (fun r => 1 + A.trace * r + q.eval r * r ^ 2) from
    funext (fun r => Matrix.det_one_add_smul r A)]
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul A.trace).const_add 1).add
    ((q.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℝ)).pow 2))
  simpa using! h

/-- Differentiate along (I + rA)Y. This works even for singular Y. -/
theorem fderiv_det_mul (A Y : Mat k) :
    fderiv ℝ (fun U : Mat k => U.det) Y (A * Y) = A.trace * Y.det := by
  let c := fun r : ℝ => Y + r • (A * Y)
  have hc : HasDerivAt c (A * Y) 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const (A * Y)).const_add Y
  have h := (det_differentiable (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  rw [show c 0 = Y by simp [c] ] at h
  apply h.unique
  have e : (fun U : Mat k => U.det) ∘ c = fun r : ℝ => (1 + r • A).det * Y.det := by
    funext r
    change (Y + r • (A * Y)).det = _
    rw [← Matrix.det_mul, add_mul, one_mul, smul_mul_assoc]
  rw [e]
  exact (det_identity_line A).mul_const Y.det

theorem det_derivWithin {Y : ℝ → Mat k} {A : Mat k} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Y (A * Y t) s t) :
    HasDerivWithinAt (fun r => (Y r).det) (A.trace * (Y t).det) s t := by
  rw [← fderiv_det_mul]
  exact (det_differentiable (Y t)).hasFDerivAt.comp_hasDerivWithinAt t h

private theorem scalar_liouville {b u : ℝ → ℝ} {T : ℝ} (hb : ContinuousOn b (Icc 0 T))
    (h0 : u 0 = 1) (hu : ∀ x ∈ Icc 0 T, HasDerivWithinAt u (b x * u x) (Icc 0 T) x) :
    ∀ x ∈ Icc 0 T, u x = Real.exp (∫ r in (0:ℝ)..x, b r) := by
  let J := fun x => ∫ r in (0:ℝ)..x, b r
  let g := fun x => u x * Real.exp (-J x)
  have hd (x) (hx : x ∈ Icc 0 T) : HasDerivWithinAt J (b x) (Icc 0 T) x := by
    have : Fact (x ∈ Icc 0 T) := ⟨hx⟩
    have hix : ContinuousOn b (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      exact hb.mono (Icc_subset_Icc_right hx.2)
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
      hix.intervalIntegrable ⟨Icc 0 T, self_mem_nhdsWithin,
        hb.aestronglyMeasurable measurableSet_Icc⟩ (hb x hx)
  have hg (x) (hx : x ∈ Icc 0 T) : HasDerivWithinAt g 0 (Icc 0 T) x := by
    convert (hu x hx).mul (hd x hx).neg.exp using 1
    ring
  have hconst : ∀ x ∈ Icc 0 T, g x = 1 := by
    refine eq_of_derivWithin_eq (f := g) (g := fun _ => (1:ℝ))
      (fun x hx => (hg x hx).differentiableWithinAt) (differentiableOn_const _) ?_ ?_
    · intro x hx
      have uniq := uniqueDiffOn_Icc (lt_of_le_of_lt hx.1 hx.2) x (mem_Icc_of_Ico hx)
      exact ((hg x (mem_Icc_of_Ico hx)).derivWithin uniq).trans
        ((hasDerivWithinAt_const x (Icc 0 T) (1:ℝ)).derivWithin uniq).symm
    · simp [g, J, h0]
  intro x hx
  have he := hconst x hx
  unfold g at he
  rw [Real.exp_neg, ← div_eq_mul_inv] at he
  exact (div_eq_one_iff_eq (Real.exp_ne_zero _)).mp he

theorem liouville {A Y : ℝ → Mat k} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    (h0 : Y 0 = 1) (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (A t * Y t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, (Y t).det = Real.exp (∫ r in (0:ℝ)..t, (A r).trace) :=
  scalar_liouville (u := fun t => (Y t).det) (b := fun r => (A r).trace)
    ((Matrix.traceLinearMap (Fin k) ℝ ℝ).continuous_of_finiteDimensional.comp_continuousOn hA)
    (by simp [h0]) (fun t ht => det_derivWithin (hy t ht))

theorem liouville_pos_log {A Y : ℝ → Mat k} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    (h0 : Y 0 = 1) (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (A t * Y t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < (Y t).det ∧ Real.log (Y t).det = ∫ r in (0:ℝ)..t, (A r).trace := by
  rw [liouville hA h0 hy t ht, Real.log_exp]
  exact ⟨Real.exp_pos _, rfl⟩

variable {s : Spectrum k} {p : Ray s} {Φ : ℝ → Mat k} {t : ℝ}

theorem continuousOn_B (p : Ray s) : ContinuousOn (B p) (time p) := by
  have hx : ContinuousOn (x p) (time p) := continuousOn_const.sub continuousOn_id
  exact continuousOn_const.sub
    ((hx.inv₀ (fun _ ht => (x_pos p ht).ne')).smul continuousOn_const)

theorem IsPropagator.det_eq_exp (h : IsPropagator p Φ) (ht : t ∈ time p) :
    (Φ t).det = Real.exp (∫ r in (0:ℝ)..t, (B p r).trace) := by
  have sub : Icc 0 t ⊆ time p := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  exact liouville ((continuousOn_B p).mono sub) h.initial
    (fun u hu => (h.ode u (sub hu)).mono sub) t ⟨ht.1, le_rfl⟩

theorem IsPropagator.det_pos (h : IsPropagator p Φ) (ht : t ∈ time p) :
    0 < (Φ t).det := by
  rw [h.det_eq_exp ht]
  exact Real.exp_pos _

theorem IsPropagator.log_det (h : IsPropagator p Φ) (ht : t ∈ time p) :
    Real.log (Φ t).det = ∫ r in (0:ℝ)..t, (B p r).trace := by
  rw [h.det_eq_exp ht, Real.log_exp]

end HGM.P1
