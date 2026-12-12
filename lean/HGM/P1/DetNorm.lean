module
public import Mathlib.Analysis.Matrix.PosDef

public import HGM.P1.Setup
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate InnerProductSpace
namespace HGM.P1

variable {k : ℕ} (U : Mat k)

/-- Singular values indexed by the orthonormal eigenbasis of UᵀU. -/
def singularValue (i : Fin k) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self U).isHermitian.eigenvalues i)

def rightBasis : OrthonormalBasis (Fin k) ℝ (Vec k) :=
  (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian.eigenvectorBasis

theorem singularValue_nonneg (i : Fin k) : 0 ≤ singularValue U i := Real.sqrt_nonneg _

theorem singularValue_sq (i : Fin k) :
    singularValue U i ^ 2 =
      (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian.eigenvalues i :=
  Real.sq_sqrt ((Matrix.posSemidef_conjTranspose_mul_self U).eigenvalues_nonneg i)

theorem rightBasis_norm (i : Fin k) : ‖rightBasis U i‖ = 1 :=
  (rightBasis U).orthonormal.1 i

private theorem gram_apply (i : Fin k) :
    op (Uᴴ * U) (rightBasis U i) = singularValue U i ^ 2 • rightBasis U i := by
  rw [singularValue_sq]
  apply (WithLp.equiv 2 (Fin k → ℝ)).injective
  change (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (Uᴴ * U) (rightBasis U i)).ofLp = _
  rw [Matrix.ofLp_toEuclideanCLM]
  exact (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian.mulVec_eigenvectorBasis i

private theorem gram_inner (x y : Vec k) :
    ⟪op (Uᴴ * U) x, y⟫_ℝ = ⟪op U x, op U y⟫_ℝ := by
  unfold op
  rw [map_mul, show Uᴴ = star U from rfl, map_star]
  exact ContinuousLinearMap.adjoint_inner_left (op U) y (op U x)

theorem singularValue_eq_norm (i : Fin k) :
    singularValue U i = ‖op U (rightBasis U i)‖ := by
  have h := gram_inner U (rightBasis U i) (rightBasis U i)
  rw [gram_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    rightBasis_norm, one_pow, mul_one, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (singularValue_nonneg U i) (norm_nonneg _)).mp h

theorem singularValue_le_opNorm (i : Fin k) : singularValue U i ≤ opNorm U := by
  rw [singularValue_eq_norm]
  simpa only [rightBasis_norm, mul_one] using norm_apply_le U (rightBasis U i)

/-- No nonsingularity assumption is needed, including when the product vanishes. -/
theorem abs_det_eq_prod_singularValue : |U.det| = ∏ i, singularValue U i := by
  apply (sq_eq_sq₀ (abs_nonneg _) (Finset.prod_nonneg fun i _ => singularValue_nonneg U i)).mp
  rw [sq_abs, ← Finset.prod_pow]
  simp_rw [singularValue_sq]
  have h := (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian.det_eq_prod_eigenvalues
  simpa only [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq,
    RCLike.ofReal_real_eq_id, id_eq] using h

theorem abs_det_le_opNorm_pow : |U.det| ≤ opNorm U ^ k := by
  rw [abs_det_eq_prod_singularValue]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => singularValue_nonneg U i)
    (fun i _ => singularValue_le_opNorm U i)

theorem det_root_le_opNorm (hk : 0 < k) :
    |U.det| ^ (1 / (k : ℝ)) ≤ opNorm U := by
  rw [one_div]
  have h := Real.rpow_le_rpow (abs_nonneg _) (abs_det_le_opNorm_pow U)
    (show 0 ≤ (k : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (show 0 ≤ opNorm U from norm_nonneg _) hk.ne'] at h

/-- Parseval in the right singular basis bounds every stretch by the largest one. -/
private theorem opNorm_le_of_singularValues {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, singularValue U i ≤ c) : opNorm U ≤ c := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro x hx
  apply (sq_le_sq₀ (norm_nonneg _) hc).mp
  let b := rightBasis U
  have coeff (i : Fin k) :
      ⟪op (Uᴴ * U) x, b i⟫_ℝ = singularValue U i ^ 2 * ⟪x, b i⟫_ℝ := by
    rw [gram_inner, real_inner_comm, ← gram_inner]
    unfold b
    rw [gram_apply, real_inner_smul_left, real_inner_comm]
  calc
    ‖op U x‖ ^ 2 = ⟪op (Uᴴ * U) x, x⟫_ℝ := by rw [gram_inner, real_inner_self_eq_norm_sq]
    _ = ∑ i, ⟪op (Uᴴ * U) x, b i⟫_ℝ * ⟪b i, x⟫_ℝ :=
      (b.sum_inner_mul_inner _ _).symm
    _ ≤ ∑ i, c ^ 2 * (⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [coeff, mul_assoc, real_inner_comm x (b i)]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (singularValue_nonneg U i) hc).mpr (h i)) (mul_self_nonneg _)
    _ = c ^ 2 := by
      rw [← Finset.mul_sum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]

def sigmaMax := sSup (Set.range (singularValue U))

theorem opNorm_isGreatest_singularValue (hk : 0 < k) :
    IsGreatest (Set.range (singularValue U)) (opNorm U) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (singularValue U)
    ⟨⟨0,hk⟩, Finset.mem_univ _⟩
  have h := opNorm_le_of_singularValues U (singularValue_nonneg U i)
    (fun j => hi j (Finset.mem_univ j))
  refine ⟨⟨i, le_antisymm (singularValue_le_opNorm U i) h⟩, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact singularValue_le_opNorm U j

theorem sigmaMax_eq_opNorm (hk : 0 < k) : sigmaMax U = opNorm U :=
  (opNorm_isGreatest_singularValue U hk).csSup_eq

theorem sigmaMax_isGreatest_stretch (hk : 0 < k) :
    IsGreatest ((fun x : Vec k => ‖op U x‖) '' {x | ‖x‖ = 1}) (sigmaMax U) := by
  rw [sigmaMax_eq_opNorm U hk]
  obtain ⟨i, hi⟩ := (opNorm_isGreatest_singularValue U hk).1
  refine ⟨⟨rightBasis U i, rightBasis_norm U i, (singularValue_eq_norm U i).symm.trans hi⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change ‖x‖ = 1 at hx
  simpa only [hx, mul_one] using norm_apply_le U x

theorem det_root_le_sigmaMax (hk : 0 < k) :
    |U.det| ^ (1 / (k : ℝ)) ≤ sigmaMax U := by
  rw [sigmaMax_eq_opNorm U hk]
  exact det_root_le_opNorm U hk

end HGM.P1
