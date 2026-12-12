module

public import HGM.Definitions
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section
set_option maxHeartbeats 1000000


open scoped Matrix.Norms.L2Operator

noncomputable section
namespace HGM.P1

variable {k : ℕ}

abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def op (M : Mat k) : Vec k →L[ℝ] Vec k :=
  Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) M

def opNorm (M : Mat k) := ‖op M‖

theorem norm_apply_le (M : Mat k) (b : Vec k) :
    ‖op M b‖ ≤ opNorm M * ‖b‖ := (op M).le_opNorm b

variable (s : Spectrum k)

def a (i : Fin k) : ℝ := (s.mult i : ℝ) / 2
def v : Vec k := (WithLp.equiv 2 _).symm fun i => Real.sqrt (a s i)
def A := ∑ i, a s i
def Λ := Matrix.diagonal s.lam
def invΛ := Matrix.diagonal fun i => (s.lam i)⁻¹
def R := Matrix.diagonal fun i => s.lam i / v s i
def first : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) s.two_le⟩

theorem a_pos (i : Fin k) : 0 < a s i :=
  div_pos (Nat.cast_pos.mpr (s.mult_pos i)) (by norm_num)

theorem v_pos (i : Fin k) : 0 < v s i := Real.sqrt_pos.2 (a_pos s i)

theorem A_pos : 0 < A s :=
  Finset.sum_pos (fun i _ => a_pos s i) ⟨first s, Finset.mem_univ _⟩

theorem R_diag_pos (i : Fin k) : 0 < R s i i := by
  simp only [R, Matrix.diagonal_apply_eq]
  exact div_pos (s.pos i) (v_pos s i)

structure Ray (s : Spectrum k) where
  gap : Gap k
  x₀ : ℝ
  z : ℝ
  start_pos : 0 < x₀
  lower : s.lam gap.left < z
  upper : z < s.lam gap.right

variable {s} (p : Ray s)

def time := Set.Ico 0 p.x₀
def x (t : ℝ) := p.x₀ - t
def γ := p.z / (2 * s.lam (first s))

theorem zero_mem : 0 ∈ time p := ⟨le_rfl, p.start_pos⟩
theorem z_pos : 0 < p.z := (s.pos _).trans p.lower
theorem gamma_pos : 0 < γ p :=
  div_pos (z_pos p) (mul_pos (by norm_num) (s.pos _))

variable {t : ℝ}

theorem x_pos (ht : t ∈ time p) : 0 < x p t := sub_pos.mpr ht.2

theorem zx_pos (ht : t ∈ time p) : 0 < p.z * x p t :=
  mul_pos (z_pos p) (x_pos p ht)

theorem in_region (ht : t ∈ time p) :
    (x p t, p.z * x p t) ∈ region s p.gap :=
  ⟨x_pos p ht, mul_lt_mul_of_pos_right p.lower (x_pos p ht),
    mul_lt_mul_of_pos_right p.upper (x_pos p ht)⟩

theorem gap_ne (i : Fin k) : s.lam i - p.z ≠ 0 := by
  have h := lam_sub_z_ne_zero (in_region p (zero_mem p)) i
  simpa [HGM.z, mul_div_cancel_right₀ _ (x_pos p (zero_mem p)).ne'] using h

def u (S₁ S₂ : ℝ → Vec k) (r : ℝ) := S₁ r - S₂ r
def w (U : ℝ → Vec k) (t : ℝ) := op (R s) (U (x p t))

/-- Reverse-time generator in the original S coordinates. -/
def B (t : ℝ) : Mat k :=
  (p.z / 2) • invΛ s - (x p t)⁻¹ •
    Matrix.vecMulVec (fun i => a s i / s.lam i) s.lam

def C (t : ℝ) : Mat k :=
  (p.z / 2) • invΛ s - (x p t)⁻¹ • Matrix.vecMulVec (v s) (v s)

def IsSolution (Y : ℝ → Vec k) : Prop :=
  ∀ t ∈ time p, HasDerivWithinAt Y (op (B p t) (Y t)) (time p) t

structure IsPropagator (Φ : ℝ → Mat k) : Prop where
  initial : Φ 0 = 1
  ode : ∀ t ∈ time p, HasDerivWithinAt Φ (B p t * Φ t) (time p) t

def Propagates (Φ : ℝ → Mat k) (U : ℝ → Vec k) : Prop :=
  ∀ t ∈ time p, U (x p t) = op (Φ t) (U p.x₀)

theorem IsSolution.continuous {Y : ℝ → Vec k} (h : IsSolution p Y) :
    ContinuousOn Y (time p) := fun t ht => (h t ht).continuousWithinAt

theorem IsPropagator.continuous {Φ : ℝ → Mat k} (h : IsPropagator p Φ) :
    ContinuousOn Φ (time p) := fun t ht => (h.ode t ht).continuousWithinAt

end HGM.P1
