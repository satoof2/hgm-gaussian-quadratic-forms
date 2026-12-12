module

public import HGM.System
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
set_option maxHeartbeats 1000000


/-! T4 (4a). The unreduced M block in the coordinate u = y/x - λⱼ. -/
noncomputable section
namespace HGM.Connection
open Matrix Module Module.End

variable {k : ℕ} (s : Spectrum k) (j : Fin k)

/-- There is a spectral point on either side of j. -/
def Internal : Prop := ∃ l r : Fin k, l < j ∧ j < r

def rho : ℝ := (s.n : ℝ) / 2 - s.mult j / 2 - 1

def row (i l : Fin k) : ℝ :=
  (if l = i then (s.n : ℝ) / 2 - 1 else 0) - s.mult i / 2

def R := vecMulVec (Pi.single j (1 : ℝ)) (row s j)

def B (u : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i l => if i = j then 0 else row s i l / (s.lam j + u - s.lam i)

theorem B_analytic (i l : Fin k) : AnalyticAt ℝ (fun u => B s j u i l) 0 := by
  by_cases h : i = j
  · simp only [B, of_apply, ite_eq_left h]
    exact analyticAt_const
  simp only [B, of_apply, ite_eq_right h]
  apply AnalyticAt.fun_div analyticAt_const
    ((analyticAt_const.add analyticAt_id).sub analyticAt_const)
  simpa using! sub_ne_zero.mpr (s.ordered.injective.ne (Ne.symm h))

theorem analytic_rows :
    AnalyticAt ℝ (fun u i l => B s j u i l) 0 :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun l => B_analytic s j i l

theorem rho_nonneg (hj : Internal j) : 0 ≤ rho s j := by
  obtain ⟨l,r,hl,hr⟩ := hj
  have h : s.mult l + s.mult j + s.mult r ≤ s.n := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := s.mult)
      (Finset.subset_univ {l,j,r}) (fun _ _ _ => Nat.zero_le _)
    simpa [Spectrum.n, hl.ne, hr.ne, (hl.trans hr).ne, add_assoc] using! hsum
  have h' : s.mult j + 2 ≤ s.n := by have := s.mult_pos l; have := s.mult_pos r; omega
  have h'' : (s.mult j : ℝ) + 2 ≤ s.n := by exact_mod_cast h'
  unfold rho
  linarith

theorem R_single (l : Fin k) :
    R s j *ᵥ Pi.single l 1 = row s j l • (Pi.single j 1 : Fin k → ℝ) := by
  rw [mulVec_single_one]
  ext i
  simp [R, vecMulVec_apply, mul_comm]

theorem R_eigen : R s j *ᵥ Pi.single j 1 = rho s j • (Pi.single j 1 : Fin k → ℝ) := by
  rw [R_single, show row s j j = rho s j by simp [row, rho]; ring]

/-- A preimage of the leading vector for the logarithmic solution when ρ = 0. -/
theorem R_preimage (hj : Internal j) :
    ∃ w : Fin k → ℝ, R s j *ᵥ w = Pi.single j 1 := by
  obtain ⟨l,_,hl,_⟩ := hj
  have hp : (0 : ℝ) < s.mult j := by exact_mod_cast s.mult_pos j
  have hn : row s j l ≠ 0 := by
    rw [row, ite_eq_right hl.ne]
    linarith
  refine ⟨(row s j l)⁻¹ • (Pi.single l 1 : Fin k → ℝ), ?_⟩
  rw [mulVec_smul, R_single, inv_smul_smul₀ hn]

theorem R_sq : R s j ^ 2 = rho s j • R s j := by
  rw [pow_two]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, smul_mulVec, R_single, mulVec_smul, R_eigen, smul_comm]

theorem R_ne (hj : Internal j) : R s j ≠ 0 := by
  obtain ⟨l,_,hl,_⟩ := hj
  intro h
  have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j l) h
  simp [R, vecMulVec_apply, row, hl.ne] at he
  exact (s.mult_pos j).ne' he

theorem R_rank (hj : Internal j) : (R s j).rank = 1 := by
  apply le_antisymm
  · rw [R, vecMulVec_eq (Fin 1)]
    exact (rank_mul_le_left _ _).trans (by simpa using!
      (replicateCol (Fin 1) (Pi.single j (1 : ℝ))).rank_le_card_width)
  · change 0 < Module.finrank ℝ (LinearMap.range (R s j).mulVecLin)
    apply Module.finrank_pos_iff.mpr
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    apply R_ne s j hj
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨_, LinearMap.mem_range_self (R s j).mulVecLin (Pi.single i 1)⟩ :
        LinearMap.range (R s j).mulVecLin) 0)

theorem nilpotent_case (hj : Internal j) (h : rho s j = 0) :
    R s j ≠ 0 ∧ R s j ^ 2 = 0 := ⟨R_ne s j hj, by rw [R_sq, h, zero_smul]⟩

theorem R_spectrum (hj : Internal j) : spectrum ℝ (R s j) = {0, rho s j} := by
  ext μ
  rw [← AlgEquiv.spectrum_eq (toLinAlgEquiv <| Pi.basisFun ℝ (Fin k)),
    ← hasEigenvalue_iff_mem_spectrum]
  change HasEigenvalue (R s j).toLin' μ ↔ μ = 0 ∨ μ = rho s j
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have he : R s j *ᵥ v = μ • v := hv.apply_eq_smul
    have eq : (μ * (μ - rho s j)) • v = 0 := by
      have hh := mulVec_mulVec v (R s j) (R s j)
      rw [he, mulVec_smul, he, ← pow_two, R_sq, smul_mulVec, he] at hh
      rw [mul_sub, mul_comm μ (rho s j), sub_smul, mul_smul, mul_smul, hh, sub_self]
    simpa [sub_eq_zero] using! (smul_eq_zero.mp eq).resolve_right hv.2
  · rintro (rfl|rfl)
    · obtain ⟨l,r,hl,hr⟩ := hj
      apply hasEigenvalue_of_hasEigenvector (x := Pi.single l 1 - Pi.single r 1)
      constructor
      · rw [mem_eigenspace_iff, toLin'_apply, mulVec_sub, R_single, R_single]
        simp [row, hl.ne, hr.ne']
      · intro h
        simpa [Pi.single_apply, (hl.trans hr).ne] using! congrFun h l
    · apply hasEigenvalue_of_hasEigenvector (x := Pi.single j 1)
      exact ⟨mem_eigenspace_iff.mpr (R_eigen s j), fun h => by simpa using! congrFun h j⟩

theorem split_entry (u : ℝ) (i l : Fin k) :
    (u⁻¹ • R s j + B s j u) i l = row s i l / (s.lam j + u - s.lam i) := by
  by_cases h : i = j
  · subst i
    simp [R, B, vecMulVec_apply, div_eq_mul_inv, mul_comm]
  · simp [R, B, vecMulVec_apply, h]

theorem split_action (u : ℝ) (v : Fin k → ℝ) (i : Fin k) :
    ((u⁻¹ • R s j + B s j u) *ᵥ v) i =
      (((s.n : ℝ)/2 - 1) * v i - s.mult i / 2 * ∑ l, v l) / (s.lam j + u - s.lam i) := by
  simp only [mulVec, dotProduct, split_entry, div_eq_mul_inv]
  simp [row, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul]
  ring

theorem split_rhs {x : ℝ} (hx : 0 < x) (u : ℝ) (v : Full k) (i : Fin k) :
    x * fullRhs s x (x * (s.lam j + u)) v .y (.M i) =
      ((u⁻¹ • R s j + B s j u) *ᵥ (fun l => v (.M l))) i := by
  rw [split_action, fullRhs, mY, density, Spectrum.h, z, mul_div_cancel_left₀ _ hx.ne',
    ← neg_sub (s.lam j + u) (s.lam i), div_neg, mul_neg, ← mul_div_assoc, ← neg_div]
  congr 1
  field_simp
  ring

/-- Reparametrize a solution of (4) away from the pole. -/
theorem M_deriv {r : ℕ} {b : Spectrum (r+1)} (a : Fin (r+1))
    {x u : ℝ} (hx : 0 < x) (_hu : u ≠ 0) {V : ℝ → ℝ → Full (r+1)}
    (h : FullSystem b x (x * (b.lam a + u)) V) (i : Fin (r+1)) :
    HasDerivAt (fun t => V x (x * (b.lam a + t)) (.M i))
      (((u⁻¹ • R b a + B b a u) *ᵥ (fun l => V x (x * (b.lam a + u)) (.M l))) i) u := by
  have hd : HasDerivAt (fun t => x * (b.lam a + t)) x u := by
    simpa using! ((hasDerivAt_id' u).const_add (b.lam a)).const_mul x
  rw [← split_rhs b a hx, mul_comm]
  exact (h.2 .y (.M i)).comp u hd

end HGM.Connection
