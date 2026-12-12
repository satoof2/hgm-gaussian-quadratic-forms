module

public import Mathlib.Analysis.Distribution.Distribution
public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Inequality
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.CharacteristicRadical
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic

public section

namespace HGM.T5.Probe

open scoped Distributions
open TopologicalSpace

theorem lift_inj {σ A : Type} [Semiring A] [Algebra ℂ A] [Nontrivial A]
    (x d : σ → A) (h : IsWeylPair x d) :
    Function.Injective (WeylAlgebra.lift ℂ ⟨(x,d), h⟩) :=
  WeylAlgebra.ringHom_injective_of_charZero ℂ σ A
    (WeylAlgebra.lift ℂ ⟨(x,d), h⟩).toRingHom

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem lf_test (Ω : Opens E) (f : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) :
    Continuous f ↔ ∀ (K : Compacts E) (h : (K : Set E) ⊆ Ω),
      Continuous (f ∘ TestFunction.ofSupportedIn h) :=
  TestFunction.continuous_iff_continuous_comp f

end HGM.T5.Probe
