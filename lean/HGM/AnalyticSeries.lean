module
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import HGM.Transport.Fundamental
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
open ContinuousMultilinearMap Filter Topology Set Metric
open scoped ENNReal NNReal
namespace HGM.AnalyticSystem
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
local notation "Op" => (F →L[ℝ] E →L[ℝ] F)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Combine homogeneous pieces of degrees i and j, preserving the operator norm bound. -/
def convolution {i j n : ℕ} (h : i + j = n)
    (a : E [×i]→L[ℝ] (F →L[ℝ] G)) (u : E [×j]→L[ℝ] F) : E [×n]→L[ℝ] G :=
  domDomCongrₗᵢ ℝ E G (finSumFinEquiv.trans (finCongr h))
    ((currySumEquiv ℝ (Fin i) (Fin j) E G).symm
      (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin j => E) F G).flip u).compContinuousMultilinearMap a))

private theorem convolution_le {i j n : ℕ} (h : i + j = n)
    (a : E [×i]→L[ℝ] (F →L[ℝ] G)) (u : E [×j]→L[ℝ] F) :
    ‖convolution h a u‖ ≤ ‖a‖ * ‖u‖ := by
  simp only [convolution, LinearIsometryEquiv.norm_map]
  rw [mul_comm]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) ?_) (norm_nonneg a))
  intro L
  rw [mul_comm]
  exact L.norm_compContinuousMultilinearMap_le u

def term {i j n : ℕ} (h : i + j = n)
    (a : E [×i]→L[ℝ] Op) (u : E [×j]→L[ℝ] F) : E [×n.succ]→L[ℝ] F :=
  (continuousMultilinearCurryRightEquiv' ℝ n E F).symm (convolution h a u)

-- Supply the standard operator norm explicitly for the nested map space.
local instance opNormInst (j : ℕ) : Norm (E [×j]→L[ℝ] Op) :=
  @hasOpNorm' ℝ (Fin j) E Op _ _ _ _ _ _

private theorem term_le {i j n : ℕ} (h : i + j = n)
    (a : E [×i]→L[ℝ] Op) (u : E [×j]→L[ℝ] F) :
    ‖term h a u‖ ≤ ‖a‖ * ‖u‖ := by
  rw [term, LinearIsometryEquiv.norm_map]
  exact convolution_le h a u

private theorem term_diag {i j n : ℕ} (h : i + j = n)
    (a : E [×i]→L[ℝ] Op) (u : E [×j]→L[ℝ] F) (x : E) :
    term h a u (fun _ => x) = a (fun _ => x) (u (fun _ => x)) x := by
  rfl

abbrev Expansion (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  FormalMultilinearSeries ℝ E X

variable (a : Expansion (E := E) (F →L[ℝ] E →L[ℝ] F)) (v : F)

/-- Integrate the homogeneous Cauchy product along each radius. -/
def coeff : (n : ℕ) → E [×n]→L[ℝ] F
  | 0 => constOfIsEmpty ℝ _ v
  | n+1 => ((n:ℝ)+1)⁻¹ • ∑ ij : ↥(Finset.antidiagonal n),
      term (Finset.mem_antidiagonal.mp ij.property) (a ij.val.1) (coeff ij.val.2)
termination_by n => n
decreasing_by
  have := Finset.mem_antidiagonal.mp ij.property
  omega

def series : FormalMultilinearSeries ℝ E F := fun n => coeff a v n

theorem diag (n : ℕ) (x : E) :
    (n+1) • series a v (n+1) (fun _ => x) =
    ∑ ij : ↥(Finset.antidiagonal n), a ij.val.1 (fun _ => x)
      (series a v ij.val.2 (fun _ => x)) x := by
  unfold series
  rw [coeff, smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one,
    smul_inv_smul₀ (by positivity : (n:ℝ)+1 ≠ 0)]
  simp only [sum_apply, term_diag]

/-- The n+1 terms on the antidiagonal cancel the integration factor 1/(n+1). -/
theorem series_radius (h : 0 < FormalMultilinearSeries.radius a) : 0 < (series a v).radius := by
  obtain ⟨C,r,hC,hr,ha⟩ := FormalMultilinearSeries.le_mul_pow_of_radius_pos a h
  let D := max C r
  have hD : 0 < D := lt_of_lt_of_le hC (le_max_left _ _)
  have bound (n) : ‖coeff a v n‖ ≤ ‖v‖ * D^n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [coeff, norm_constOfIsEmpty, pow_zero, mul_one]
      | succ n =>
        rw [coeff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
        apply (inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : ↥(Finset.antidiagonal n), ‖v‖ * D^(n+1) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            have e := Finset.mem_antidiagonal.mp ij.property
            refine (term_le _ _ _).trans ?_
            have ha' : ‖a ij.val.1‖ ≤ D * D^ij.val.1 :=
              (ha _).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hr.le
                (le_max_right _ _) _) (by positivity) hD.le)
            refine (mul_le_mul ha' (ih ij.val.2 (by omega)) (norm_nonneg _) (by positivity)).trans ?_
            rw [pow_succ, ← congrArg (fun m : ℕ => D^m) e, pow_add]
            exact le_of_eq (by ring)
          _ = _ := by simp [Finset.Nat.card_antidiagonal]
  let R : ℝ≥0 := ⟨D⁻¹, by positivity⟩
  have hp : 0 < R := inv_pos.mpr hD
  refine (ENNReal.coe_pos.mpr hp).trans_le ((series a v).le_radius_of_bound ‖v‖ ?_)
  intro n
  refine (mul_le_mul_of_nonneg_right (bound n) (by positivity : 0 ≤ (R:ℝ)^n)).trans ?_
  change ‖v‖ * D^n * (D⁻¹)^n ≤ ‖v‖
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hD.ne', one_pow, mul_one]

end HGM.AnalyticSystem
