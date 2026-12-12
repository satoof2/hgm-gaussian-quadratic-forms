module
public import HGM.Connection.Residue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
open Filter Topology HGM.Connection
namespace HGM.Examples.ResidueIdentities

variable {k : ℕ} {s : Spectrum k} {j : Fin k}
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

theorem square_zero (h : rho s j = 0) : R s j * R s j = 0 := by
  rw [← pow_two, R_sq, h, zero_smul]

def ad (A X : Mat k) := A * X - X * A

theorem cube_zero (A X : Mat k) (h : A * A = 0) : ad A (ad A (ad A X)) = 0 := by
  have l (Y : Mat k) : A * (A * Y) = 0 := by rw [← mul_assoc, h, zero_mul]
  unfold ad
  simp only [mul_sub, sub_mul, mul_assoc, h, l, mul_zero, sub_zero, zero_sub,
    neg_mul, mul_neg, sub_self]

def D (A : Mat k) : Module.End ℝ (Mat k) where
  toFun := ad A
  map_add' := by intro x y; simp [ad, mul_add, add_mul]; abel
  map_smul' := by intro c x; simp [ad, smul_sub]

def invSum (A : Mat k) (c : ℝ) : Module.End ℝ (Mat k) :=
  c⁻¹ • (1 : Module.End ℝ (Mat k)) + (c⁻¹)^2 • D A + (c⁻¹)^3 • (D A * D A)

theorem inverse (h : rho s j = 0) (m : ℕ) (hm : 0 < m) :
    let L := (m : ℝ) • (1 : Module.End ℝ (Mat k)) - D (R s j)
    let S := invSum (R s j) m
    L * S = 1 ∧ S * L = 1 := by
  have hz : D (R s j) * (D (R s j) * D (R s j)) = 0 := by
    apply LinearMap.ext
    intro X
    exact cube_zero _ X (square_zero h)
  have hn : (m : ℝ) ≠ 0 := by positivity
  have e (r : ℕ) : (m : ℝ) * (m : ℝ)⁻¹ ^ (r+1) = (m : ℝ)⁻¹ ^ r := by
    rw [pow_succ']; field_simp
  have er (r : ℕ) : (m : ℝ)⁻¹ ^ (r+1) * (m : ℝ) = (m : ℝ)⁻¹ ^ r := by rw [mul_comm, e]
  constructor <;>
    simp only [invSum, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, mul_assoc, hz, smul_add, smul_sub, smul_zero, smul_smul, mul_inv_cancel₀ hn,
      one_smul, e 2, e 1, er 2, er 1, inv_mul_cancel₀ hn, pow_one] <;> abel

def edge : Spectrum 2 where
  two_le := le_rfl
  lam := ![1,2]
  pos := by intro i; fin_cases i <;> norm_num
  ordered := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  mult := fun _ => 1
  mult_pos := fun _ => one_pos

theorem edge_rho : edge.n - edge.mult 0 = 1 ∧ rho edge 0 = -(1/2) := by
  norm_num [rho, Spectrum.n, edge, Fin.sum_univ_two]

theorem jacobian (u v : ℝ) : HasDerivAt (fun t => u*t^4) (4*u*v^3) v := by
  convert ((hasDerivAt_id' v).pow 4).const_mul u using 1
  norm_num
  ring

theorem limit : Tendsto (fun v : ℝ => v^3 * Real.log v) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun v : ℝ => v^3 * Real.log v) := by
    simp_rw [show ∀ v : ℝ, v^3 * Real.log v = v^2 * (v * Real.log v) from fun v => by ring]
    exact (continuous_id'.pow 2).mul Real.continuous_mul_log
  simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

end HGM.Examples.ResidueIdentities
