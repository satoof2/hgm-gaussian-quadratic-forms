module

public import HGM.P1.Radial
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open scoped Matrix.Norms.L2Operator Matrix
namespace HGM.P1

variable {k : ℕ} (s : Spectrum k)

def invR := Matrix.diagonal fun i => v s i / s.lam i

theorem R_invR : R s * invR s = 1 := by
  rw [R, invR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  field_simp [(s.pos i).ne', (v_pos s i).ne']

theorem invR_R : invR s * R s = 1 := by
  rw [R, invR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  field_simp [(s.pos i).ne', (v_pos s i).ne']

theorem v_sq (i : Fin k) : v s i ^ 2 = a s i :=
  Real.sq_sqrt (a_pos s i).le

private theorem scale_a (i : Fin k) :
    s.lam i / v s i * (a s i / s.lam i) = v s i := by
  field_simp [(s.pos i).ne', (v_pos s i).ne']
  rw [← v_sq s i]


theorem R_invΛ_a : (R s * invΛ s).mulVec (a s) = ⇑(v s) := by
  funext i
  rw [R, invΛ, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using scale_a s i

theorem lam_invR : Matrix.vecMul s.lam (invR s) = ⇑(v s) := by
  funext i
  rw [invR, Matrix.vecMul_diagonal]
  field_simp [(s.pos i).ne']

variable {s} (p : Ray s) (t : ℝ)

theorem C_transpose : (C p t)ᵀ = C p t := by
  ext i j
  simp only [C, invΛ, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h, mul_comm]

theorem intertwine : R s * B p t = C p t * R s := by
  ext i j
  rw [R, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [B, C, invΛ, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Matrix.diagonal_apply, mul_sub, sub_mul]
  have h : v s j * (s.lam j / v s j) = s.lam j := by
    field_simp [(v_pos s j).ne']
  congr 1
  · by_cases hij : i = j
    · subst j; ring
    · simp [hij]
  · calc
      _ = (x p t)⁻¹ * ((s.lam i / v s i * (a s i / s.lam i)) * s.lam j) := by ring
      _ = (x p t)⁻¹ * (v s i * (v s j * (s.lam j / v s j))) := by rw [scale_a, h]
      _ = _ := by ring

theorem similarity : R s * B p t * invR s = C p t := by
  rw [intertwine, mul_assoc, R_invR, mul_one]

theorem op_mul_apply (M N : Mat k) (b : Vec k) :
    op (M * N) b = op M (op N b) := by
  unfold op
  rw [map_mul]
  rfl

theorem intertwine_apply (b : Vec k) :
    op (R s) (op (B p t) b) = op (C p t) (op (R s) b) := by
  rw [← op_mul_apply, intertwine, op_mul_apply]

variable {p t}

theorem weighted_solution {U : ℝ → Vec k}
    (h : IsSolution p (fun q => U (x p q))) (ht : t ∈ time p) :
    HasDerivWithinAt (w p U) (op (C p t) (w p U t)) (time p) t := by
  have d := (op (R s)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  rw [intertwine_apply] at d
  exact d

variable {m n : Moments k}

theorem weighted_perturbation (hm : RadialData p m) (hn : RadialData p n)
    (ht : t ∈ time p) :
    HasDerivAt (w p (deltaS p m n))
      (op (C p t) (w p (deltaS p m n) t) -
        op (R s * forcing p) (deltaM p m n (x p t))) t := by
  have d := (op (R s)).hasFDerivAt.comp_hasDerivAt t (reverse_perturbation hm hn ht)
  rw [map_sub, intertwine_apply] at d
  rw [op_mul_apply]
  exact d

theorem weighted_homogeneous (hm : RadialData p m) (hn : RadialData p n)
    (common : ∀ q ∈ time p, Mray p m (x p q) = Mray p n (x p q))
    (ht : t ∈ time p) :
    HasDerivWithinAt (w p (deltaS p m n))
      (op (C p t) (w p (deltaS p m n) t)) (time p) t :=
  weighted_solution (reverse_solution hm hn common) ht

def conjugateR (s : Spectrum k) (Φ : ℝ → Mat k) (t : ℝ) :=
  R s * Φ t * invR s

variable {Φ : ℝ → Mat k}

theorem conjugate_initial (h : IsPropagator p Φ) : conjugateR s Φ 0 = 1 := by
  rw [conjugateR, h.initial, mul_one, R_invR]

theorem conjugate_ode (h : IsPropagator p Φ) (ht : t ∈ time p) :
    HasDerivWithinAt (conjugateR s Φ)
      (C p t * conjugateR s Φ t) (time p) t := by
  have d := ((h.ode t ht).const_mul (R s)).mul_const (invR s)
  rw [← mul_assoc, intertwine] at d
  unfold conjugateR
  simpa only [mul_assoc] using d

theorem conjugate_propagates {U : ℝ → Vec k} (h : Propagates p Φ U)
    (ht : t ∈ time p) :
    w p U t = op (conjugateR s Φ t) (w p U 0) := by
  unfold w conjugateR
  rw [h t ht, show x p 0 = p.x₀ by simp [x], ← op_mul_apply, ← op_mul_apply,
    mul_assoc (R s * Φ t), invR_R, mul_one]


/-- A non-scalar weight: λ = (1,3), n = (2,8), v = (1,2). -/
def unequal : Spectrum 2 where
  two_le := le_rfl
  lam := ![1,3]
  pos := by intro i; fin_cases i <;> norm_num
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num <;> revert hij <;> decide
  mult := ![2,8]
  mult_pos := by intro i; fin_cases i <;> decide

def unequalRay : Ray unequal where
  gap := ⟨0,1,rfl⟩
  x₀ := 1
  z := 2
  start_pos := by norm_num
  lower := by norm_num [unequal]
  upper := by norm_num [unequal]

theorem unequal_product :
    R unequal * B unequalRay 0 * invR unequal = !![(0 : ℝ), -2; -2, -11/3] := by
  have hv : ∀ i, v unequal i = ![(1 : ℝ), 2] i := by
    intro i
    apply (sq_eq_sq₀ (v_pos unequal i).le (by fin_cases i <;> norm_num)).mp
    rw [v_sq]
    fin_cases i <;> norm_num [a, unequal]
  ext i j
  rw [R, invR, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hv i, hv j]
  fin_cases i <;> fin_cases j <;>
    norm_num [B, invΛ, x, a, unequalRay, unequal, Matrix.diagonal_apply]

end HGM.P1
