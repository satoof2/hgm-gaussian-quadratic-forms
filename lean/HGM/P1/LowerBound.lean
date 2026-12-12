module

public import HGM.P1.Symmetrization
public import HGM.P1.Liouville
public import HGM.P1.DetNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Set Filter
open scoped Matrix.Norms.L2Operator Interval Topology
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} (p : Ray s) (t : ℝ)

theorem det_conjugateR (s : Spectrum k) (Φ : ℝ → Mat k) (t : ℝ) :
    (conjugateR s Φ t).det = (Φ t).det := by
  rw [conjugateR, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    R_invR, Matrix.det_one, one_mul]

theorem trace_vv (s : Spectrum k) : (Matrix.vecMulVec (v s) (v s)).trace = A s := by
  change (∑ i, v s i * v s i) = ∑ i, a s i
  simp_rw [← sq, v_sq]

theorem trace_C : (C p t).trace =
    p.z / 2 * (∑ i, (s.lam i)⁻¹) - (x p t)⁻¹ * A s := by
  rw [C, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_vv,
    invΛ, Matrix.trace_diagonal, smul_eq_mul, smul_eq_mul]

theorem continuousOn_C : ContinuousOn (C p) (time p) := by
  have hx : ContinuousOn (x p) (time p) := continuousOn_const.sub continuousOn_id
  exact continuousOn_const.sub
    ((hx.inv₀ (fun _ ht => (x_pos p ht).ne')).smul continuousOn_const)

def linearTerm := p.z * t / 2 * ∑ i, (s.lam i)⁻¹

/-- Geometric mean of the singular values in the original coordinates. -/
def lowerBound :=
  ((x p t / p.x₀) ^ A s * Real.exp (linearTerm p t)) ^ (1 / (k : ℝ))

variable {p t} {Φ : ℝ → Mat k}

theorem integral_trace_C (ht : t ∈ time p) :
    (∫ r in (0:ℝ)..t, (C p r).trace) =
      linearTerm p t + A s * Real.log (x p t / p.x₀) := by
  have sub : uIcc 0 t ⊆ time p := by
    rw [uIcc_of_le ht.1]
    exact fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hc : ContinuousOn (fun r => (C p r).trace) (uIcc 0 t) :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ).continuous_of_finiteDimensional.comp_continuousOn
      ((continuousOn_C p).mono sub)
  let F := fun r => linearTerm p r + A s * Real.log (x p r)
  have hd (r) (hr : r ∈ uIcc 0 t) : HasDerivAt F (C p r).trace r := by
    have hx : HasDerivAt (x p) (-1) r := (hasDerivAt_id' r).const_sub p.x₀
    have hl := ((((hasDerivAt_id' r).const_mul p.z).div_const 2).mul_const
      (∑ i, (s.lam i)⁻¹))
    convert! hl.add ((hx.log (x_pos p (sub hr)).ne').const_mul (A s)) using 1
    rw [trace_C]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    Real.log_div (x_pos p ht).ne' p.start_pos.ne']
  simp only [F, linearTerm, x, sub_zero]
  ring

theorem IsPropagator.log_det_formula (h : IsPropagator p Φ) (ht : t ∈ time p) :
    Real.log (Φ t).det = linearTerm p t + A s * Real.log (x p t / p.x₀) := by
  have sub : Icc 0 t ⊆ time p := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  rw [← integral_trace_C ht, ← det_conjugateR s Φ t]
  exact (liouville_pos_log ((continuousOn_C p).mono sub) (conjugate_initial h)
    (fun _ hu => (conjugate_ode h (sub hu)).mono sub) (t := t) ⟨ht.1, le_rfl⟩).2

theorem IsPropagator.det_formula (h : IsPropagator p Φ) (ht : t ∈ time p) :
    (Φ t).det = (x p t / p.x₀) ^ A s * Real.exp (linearTerm p t) := by
  rw [Real.rpow_def_of_pos (div_pos (x_pos p ht) p.start_pos), ← Real.exp_add,
    mul_comm (Real.log _), add_comm, ← h.log_det_formula ht, Real.exp_log (h.det_pos ht)]

/-- Proposition 1(ii), for the maximum over unit perturbations. -/
theorem IsPropagator.lower_le_sigmaMax (h : IsPropagator p Φ) (ht : t ∈ time p) :
    lowerBound p t ≤ sigmaMax (Φ t) := by
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) s.two_le
  have bound := det_root_le_sigmaMax (Φ t) hk
  rw [abs_of_pos (h.det_pos ht), h.det_formula ht] at bound
  exact bound

theorem lowerBound_zero (p : Ray s) : lowerBound p 0 = 1 := by
  simp [lowerBound, x, linearTerm, div_self p.start_pos.ne']

theorem continuous_lowerBound (p : Ray s) : Continuous (lowerBound p) := by
  have hx : Continuous (fun t => x p t / p.x₀) :=
    (continuous_const.sub continuous_id).div_const _
  have hl : Continuous (linearTerm p) := by
    unfold linearTerm
    fun_prop
  unfold lowerBound
  apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
  exact (hx.rpow_const (fun _ => Or.inr (A_pos s).le)).mul (Real.continuous_exp.comp hl)

/-- The formula extends continuously to the endpoint, even though the ODE is singular there. -/
theorem lowerBound_tendsto (p : Ray s) : Tendsto (lowerBound p) (𝓝[<] p.x₀) (𝓝 0) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) s.two_le)
  have hz : lowerBound p p.x₀ = 0 := by
    simp [lowerBound, x, Real.zero_rpow (A_pos s).ne',
      Real.zero_rpow (inv_ne_zero hk.ne')]
  rw [← hz]
  exact (continuous_lowerBound p).continuousWithinAt

end HGM.P1
