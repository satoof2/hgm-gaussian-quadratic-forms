module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW

@[expose] public section
noncomputable section
namespace HGM.T5.DifferentialPBW
open WeylAlgebra

variable (σ : Type)

/-- Differential order bounds only the D exponent of a normal monomial. -/
def F (k : ℕ) : Submodule ℂ (WeylAlgebra ℂ σ) :=
  Submodule.span ℂ (universalPbwBasis ℂ σ '' {p | p.2.degree ≤ k})

variable {σ} {k : ℕ} {w : WeylAlgebra ℂ σ}

theorem mem_iff_support :
    w ∈ F σ k ↔ ∀ p ∈ ((universalPbwBasis ℂ σ).repr w).support, p.2.degree ≤ k :=
  (universalPbwBasis ℂ σ).mem_span_image

theorem mem_iff_coeff :
    w ∈ F σ k ↔ ∀ p, k < p.2.degree → (universalPbwBasis ℂ σ).repr w p = 0 := by
  simp only [mem_iff_support, Finsupp.mem_support_iff]
  exact forall_congr' fun _ => ⟨fun h lt => Classical.byContradiction fun ne => lt.not_ge (h ne),
    fun h ne => le_of_not_gt fun lt => ne (h lt)⟩

theorem monotone_F : Monotone (F σ) :=
  fun _ _ h _ hw => mem_iff_support.mpr fun p hp => (mem_iff_support.mp hw p hp).trans h

theorem exhaustive (w : WeylAlgebra ℂ σ) : ∃ k, w ∈ F σ k := by
  classical
  exact ⟨((universalPbwBasis ℂ σ).repr w).support.sup (fun p => p.2.degree),
    mem_iff_support.mpr fun _ hp => Finset.le_sup (f := fun p => p.2.degree) hp⟩

theorem basis_mem (α β : σ →₀ ℕ) (h : β.degree ≤ k) :
    universalPbwBasis ℂ σ (α, β) ∈ F σ k :=
  Submodule.subset_span ⟨(α, β), h, rfl⟩

theorem XMonomial_mem (α : σ →₀ ℕ) : XMonomial ℂ α ∈ F σ 0 := by
  simpa using basis_mem α 0 (k := 0) (by simp)

theorem zero_eq_range :
    F σ 0 = LinearMap.range (ofMvPolynomialX ℂ σ).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (LinearMap.range_le_iff_comap.mpr ?_)
  · rintro _ ⟨⟨α, β⟩, h, rfl⟩
    have hb : β = 0 := (Finsupp.degree_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero h)
    subst β
    exact ⟨MvPolynomial.monomial α 1, by simp [ofMvPolynomialX_monomial]⟩
  · apply top_unique
    rintro p -
    change ofMvPolynomialX ℂ σ p ∈ F σ 0
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [ofMvPolynomialX_monomial]
      exact Submodule.smul_mem _ _ (XMonomial_mem α)
    | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq

theorem D_mem (i : σ) : D ℂ i ∈ F σ 1 := by
  simpa using basis_mem 0 (Finsupp.single i 1) (k := 1) (by simp)

theorem D_not_mem_zero (i : σ) : D ℂ i ∉ F σ 0 := by
  intro h
  have he := mem_iff_coeff.mp h (0, Finsupp.single i 1) (by simp)
  rw [show D ℂ i = universalPbwBasis ℂ σ (0, Finsupp.single i 1) by simp,
    Module.Basis.repr_self, Finsupp.single_eq_same] at he
  exact one_ne_zero he

end HGM.T5.DifferentialPBW
