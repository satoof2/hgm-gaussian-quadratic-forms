module

public import HGM.T5.DifferentialQuotient
public import HGM.T5.DifferentialSymbol
public import HGM.T5.PatchLower

@[expose] public section
noncomputable section
namespace HGM.T5.DifferentialRadical
open Algebra.Filtration DifferentialQuotient DimensionBridge Symbols
open DifferentialPBW (F)
variable {n : ℕ} {σ : Type}

variable (I : Ideal (WeylAlgebra ℂ σ)) (e : AssociatedGraded (F σ) ≃+* Poly n)

def equations : Ideal (Poly n) := (initial I).map (e : _ →+* _)

theorem equations_span :
    equations I e = Ideal.span {p | ∃ k, ∃ x : F σ k,
      x.val ∈ I ∧ e (symbol (F σ) k x) = p} := by
  rw [equations, initial, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_,⟨k,x,hx,rfl⟩,rfl⟩
    exact ⟨k,x,hx,rfl⟩
  · rintro ⟨k,x,hx,rfl⟩
    exact ⟨_,⟨k,x,hx,rfl⟩,rfl⟩

theorem mem_zeros (z : Phase n) :
    z ∈ zeros eval (equations I e) ↔
      ∀ k (x : F σ k), x.val ∈ I → eval z (e (symbol (F σ) k x)) = 0 := by
  rw [equations_span]
  change Ideal.span _ ≤ _ ↔ _
  rw [Ideal.span_le]
  constructor
  · exact fun h k x hx => h ⟨k,x,hx,rfl⟩
  · rintro h _ ⟨k,x,hx,rfl⟩
    exact h k x hx

private theorem transport {R S : Type} [CommRing R] [CommRing S]
    (f : R ≃+* S) (J : Ideal R) :
    J.radical.map (f : R →+* S) = (J.map (f : R →+* S)).radical := by
  apply Ideal.map_radical_of_surjective (f := (f : R →+* S)) f.surjective
  intro x hx
  have hz : x = 0 := f.injective (by rw [map_zero]; exact hx)
  rw [hz]; exact zero_mem _

theorem map_radical :
    (characteristicRadical (F σ) (step I)).map (e : _ →+* _) = (equations I e).radical := by
  rw [radical_eq]
  exact transport e (initial I)

variable {S : Set (Phase n)} (h : zeros eval (equations I e) = S)
include h

theorem vanishing_eq :
    vanishing eval S = (characteristicRadical (F σ) (step I)).map (e : _ →+* _) := by
  rw [← h, phase_nullstellensatz, map_radical]

def coordinateEquiv (hs : zeros eval (equations I e) = S) :
    (AssociatedGraded (F σ) ⧸ characteristicRadical (F σ) (step I)) ≃+* Coordinate S :=
  Ideal.quotientEquiv _ _ e (vanishing_eq I e hs)

local instance : AddCommGroup (AssociatedGradedModule (step I)) := gradedGroup (step I)

theorem support_eq_coordinate :
    Module.supportDim (AssociatedGraded (F σ)) (AssociatedGradedModule (step I)) =
      Module.supportDim (Poly n) (Coordinate S) := by
  rw [support_characteristic, ringKrullDim_eq_of_ringEquiv (coordinateEquiv I e h)]
  exact (Module.supportDim_quotient_eq_ringKrullDim _).symm

end HGM.T5.DifferentialRadical
