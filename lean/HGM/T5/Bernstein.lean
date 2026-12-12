module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic

public section

namespace HGM.T5.Bernstein

open WeylAlgebra

variable {K σ : Type*} [Field K] (I : Ideal (WeylAlgebra K σ))

/-- Total Bernstein degree on the cyclic left quotient, induced by the generator [1]. -/
noncomputable def step (k : ℕ) : Submodule K (WeylAlgebra K σ ⧸ I) :=
  (bernsteinFiltration K σ k).map (I.mkQ.restrictScalars K)

theorem filtration : IsBernsteinFiltration K σ (step I) := by
  rw [isBernsteinFiltration_iff]
  refine ⟨fun _ _ h => Submodule.map_mono (bernsteinFiltration_mono h), ?_⟩
  intro p q a ha m hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_smul I.mkQ a b⟩

theorem exhaustive : (⨆ k, step I k) = ⊤ := by
  unfold step
  rw [← Submodule.map_iSup, Algebra.Filtration.iSup_eq_top_of_isExhaustive,
    Submodule.map_top, LinearMap.range_eq_top]
  exact I.mkQ_surjective

theorem zero_ne_bot (hI : I ≠ ⊤) : step I 0 ≠ ⊥ := by
  have h : I.mkQ 1 ∈ step I 0 := ⟨1, SetLike.one_mem_graded _, rfl⟩
  intro he
  rw [he, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact hI ((Ideal.eq_top_iff_one I).mpr h)

variable [Fintype σ] [CharZero K]

theorem finite_step (k : ℕ) : Module.Finite K (step I k) := by
  unfold step
  exact Module.Finite.map _ _

/-- Eventual polynomial upper bounds in the fixed cyclic filtration. -/
def Growth (d : ℕ) : Prop :=
  ∃ C k₀ : ℕ, ∀ k ≥ k₀, Module.finrank K (step I k) ≤ C * (k + 1) ^ d

theorem holonomicFiltration (h : Growth I (Fintype.card σ)) :
    IsHolonomicFiltration K σ (step I) :=
  (isHolonomicFiltration_iff K σ _).mpr ⟨filtration I, exhaustive I, finite_step I, h⟩


theorem lower (hI : I ≠ ⊤) {d : ℕ} (h : Growth I d) : Fintype.card σ ≤ d := by
  obtain ⟨C, k₀, hb⟩ := h
  let := finite_step I
  exact (bernstein_inequality_growth (filtration I) (zero_ne_bot I hI) hb).2

theorem least (hI : I ≠ ⊤) (h : Growth I (Fintype.card σ)) :
    IsLeast {d | Growth I d} (Fintype.card σ) :=
  ⟨h, fun _ hd => lower I hI hd⟩

end HGM.T5.Bernstein
