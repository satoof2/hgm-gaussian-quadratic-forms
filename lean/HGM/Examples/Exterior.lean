module
public import HGM.SpectralReduction
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder
namespace HGM.Examples.Exterior
open HGM.Normal
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {A B : Mat n}

def Q (A : Mat n) (v : Fin n → ℝ) := v ⬝ᵥ A *ᵥ v

theorem congruence (A L : Mat n) (z : Fin n → ℝ) :
    Q (Lᴴ * A * L) z = Q A (L *ᵥ z) := by
  unfold Q
  rw [← mulVec_mulVec, ← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial,
    dotProduct_mulVec, vecMul_transpose]

theorem congruence_pos (h : A.PosDef) {L : Mat n} (hL : Function.Injective L.mulVec) :
    (Lᴴ * A * L).PosDef := h.conjTranspose_mul_mul_same hL

theorem Q_pos (h : A.PosDef) {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < Q A v := by
  simpa [Q] using h.dotProduct_mulVec_pos hv

theorem factor (h : A.PosDef) :
    ∃ R : Mat n, IsUnit R ∧ Rᴴ * R = A ∧ R.det = Real.sqrt A.det := by
  have hd : (CFC.sqrt A).det = Real.sqrt A.det := by
    rw [h.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg h.det_pos.le]
    rfl
  refine ⟨CFC.sqrt A, (isUnit_iff_isUnit_det _).mpr ?_, ?_, hd⟩
  · rw [hd]
    exact isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr h.det_pos).ne'
  · rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, ← sq, CFC.sq_sqrt A h.posSemidef.nonneg]

theorem diagonalize (ha : A.PosDef) (hb : B.PosDef) :
    ∃ (P : Mat n) (d : Fin n → ℝ), IsUnit P ∧ Pᴴ * A * P = 1 ∧
      Pᴴ * B * P = diagonal d ∧ ∀ i, 0 < d i := by
  obtain ⟨R,hR,hr,_⟩ := factor ha
  let L := (hR.unit⁻¹ : (Mat n)ˣ)
  have hL : R * (L : Mat n) = 1 := hR.unit.mul_inv
  have h := congruence_pos hb (mulVec_injective_of_isUnit L.isUnit)
  let U := h.isHermitian.eigenvectorUnitary
  refine ⟨(L : Mat n) * U.val, h.isHermitian.eigenvalues, L.isUnit.mul (show IsUnit U.val from ⟨⟨_,star U.val,U.property.2,U.property.1⟩,rfl⟩), ?_, ?_,
    h.eigenvalues_pos⟩
  · rw [← hr, ← Matrix.mul_assoc _ Rᴴ R, ← conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc R, hL, one_mul]
    exact U.property.1
  · have e := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at e
    rw [conjTranspose_mul]
    simpa [Matrix.mul_assoc, U, star_eq_conjTranspose, Function.comp_def] using e

def eigen (A B : Mat n) (r : ℝ) :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ B *ᵥ v = r • A *ᵥ v

theorem endpoints [NeZero n] (ha : A.PosDef) (hb : B.PosDef) :
    ∃ m M : ℝ, 0 < m ∧ eigen A B m ∧ eigen A B M ∧
      ∀ v, m * Q A v ≤ Q B v ∧ Q B v ≤ M * Q A v := by
  obtain ⟨P,d,hP,hA,hB,hd⟩ := diagonalize ha hb
  have eig (i) : eigen A B (d i) := by
    let u : Fin n → ℝ := Pi.single i 1
    refine ⟨P *ᵥ u, ?_, ?_⟩
    · intro e
      have z := mulVec_injective_of_isUnit hP (e.trans (mulVec_zero P).symm)
      simpa [u] using congrFun z i
    · apply mulVec_injective_of_isUnit (show IsUnit Pᴴ from hP.star)
      rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        hA, hB, one_mulVec]
      ext j
      by_cases hj : j = i <;> simp [u, mulVec, dotProduct, diagonal, hj]
  obtain ⟨i,hi⟩ := Finite.exists_min d
  obtain ⟨j,hj⟩ := Finite.exists_max d
  refine ⟨d i,d j,hd i,eig i,eig j,fun v => ?_⟩
  let w := P⁻¹ *ᵥ v
  have hw : P *ᵥ w = v := by
    rw [show w = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP),
      one_mulVec]
  rw [← hw, ← congruence A P, ← congruence B P, hA, hB]
  simp only [Q, one_mulVec, dotProduct, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro l _
    simpa [mulVec, dotProduct, diagonal, mul_comm, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hi l) (mul_self_nonneg (w l))
  · apply Finset.sum_le_sum
    intro l _
    simpa [mulVec, dotProduct, diagonal, mul_comm, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hj l) (mul_self_nonneg (w l))

theorem eigen_bounds {m M : ℝ} (ha : A.PosDef)
    (bounds : ∀ v, m * Q A v ≤ Q B v ∧ Q B v ≤ M * Q A v)
    {r : ℝ} (h : eigen A B r) : m ≤ r ∧ r ≤ M := by
  obtain ⟨v,hv,e⟩ := h
  have eq : Q B v = r * Q A v := by rw [Q,e,dotProduct_smul]; rfl
  have b := bounds v
  rw [eq] at b
  exact ⟨le_of_mul_le_mul_right b.1 (Q_pos ha hv), le_of_mul_le_mul_right b.2 (Q_pos ha hv)⟩

def cdf (A B : Mat n) (x y : ℝ) :=
  (standard (Fin n)).real {z | Q A z ≤ x ∧ Q B z ≤ y}

def marginal (A : Mat n) (x : ℝ) := (standard (Fin n)).real {z | Q A z ≤ x}

theorem exterior [NeZero n] (ha : A.PosDef) (hb : B.PosDef) :
    ∃ m M : ℝ, 0 < m ∧ eigen A B m ∧ eigen A B M ∧
      (∀ r, eigen A B r → m ≤ r ∧ r ≤ M) ∧ ∀ x y,
        (M*x ≤ y → cdf A B x y = marginal A x) ∧
        (y ≤ m*x → cdf A B x y = marginal B y) := by
  obtain ⟨m,M,hm,em,eM,b⟩ := endpoints ha hb
  have e := fun r => @eigen_bounds _ A B m M ha b r
  have hM := hm.trans_le (e m em).2
  refine ⟨m,M,hm,em,eM,e,fun x y => ?_⟩
  unfold cdf marginal
  constructor <;> intro h <;> congr 1 <;> ext z
  · exact and_iff_left_of_imp fun hz => (b z).2.trans ((mul_le_mul_of_nonneg_left hz hM.le).trans h)
  · exact and_iff_right_of_imp fun hz =>
      le_of_mul_le_mul_left ((b z).1.trans (hz.trans h)) hm

theorem proportional (A : Mat n) {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    cdf A (c • A) x y = marginal A (min x (y/c)) := by
  unfold cdf marginal
  congr 1
  ext z
  simp [Q, smul_mulVec, dotProduct_smul, le_min_iff, le_div_iff₀ hc, mul_comm]

theorem cdf_zero [NeZero n] (ha : A.PosDef) (hb : B.PosDef) {x y : ℝ}
    (h : x ≤ 0 ∨ y ≤ 0) : cdf A B x y = 0 := by
  have hz : standard (Fin n) {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton _)
  unfold cdf Measure.real
  rw [measure_mono_null _ hz, ENNReal.toReal_zero]
  intro z hz'
  change z = 0
  by_contra hn
  have hn' : (⇑z) ≠ 0 := fun e => hn (PiLp.ext fun i => congrFun e i)
  rcases h with h|h
  · exact (Q_pos ha hn').not_ge (hz'.1.trans h)
  · exact (Q_pos hb hn').not_ge (hz'.2.trans h)

end HGM.Examples.Exterior
