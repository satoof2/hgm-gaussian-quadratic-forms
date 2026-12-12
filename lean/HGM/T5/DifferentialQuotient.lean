module

public import HGM.T5.DifferentialFiltration
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.CharacteristicRadical

@[expose] public section
noncomputable section
namespace HGM.T5.DifferentialQuotient
open Algebra.Filtration DifferentialPBW
open scoped DirectSum

variable {σ : Type} (I : Ideal (WeylAlgebra ℂ σ))

def step (k : ℕ) : Submodule ℂ (WeylAlgebra ℂ σ ⧸ I) :=
  (F σ k).map (I.mkQ.restrictScalars ℂ)

theorem step_eq (k : ℕ) : step I k = quotientFiltration (F σ) I k :=
  (quotientFiltration_def (F σ) I k).symm

instance action : SetLike.GradedSMul (F σ) (step I) where
  smul_mem := by
    intro p q a b ha hb
    obtain ⟨x,hx,rfl⟩ := hb
    exact ⟨a*x, SetLike.mul_mem_graded ha hx, map_smul I.mkQ a x⟩

instance filtration : IsModuleFiltration (F σ) (prev (F σ)) (step I) (modulePrev (step I)) :=
  isModuleFiltration (fun _ _ h => Submodule.map_mono (monotone_F h))

instance exhaustiveStep : IsExhaustiveModule (step I) where
  iSup_eq_top := by
    unfold step
    rw [← Submodule.map_iSup, iSup_eq_top_of_isExhaustive, Submodule.map_top,
      LinearMap.range_eq_top]
    exact I.mkQ_surjective

def unitClass : step I 0 := ⟨I.mkQ 1, 1, SetLike.one_mem_graded _, rfl⟩

def cyclic : AssociatedGraded (F σ) →ₗ[AssociatedGraded (F σ)] AssociatedGradedModule (step I) :=
  LinearMap.toSpanSingleton _ _ (moduleSymbol (step I) 0 (unitClass I))

theorem cyclic_symbol (k : ℕ) (x : F σ k) :
    cyclic I (symbol (F σ) k x) = moduleSymbol (step I) k ⟨I.mkQ x, x, x.property, rfl⟩ := by
  change symbol (F σ) k x • moduleSymbol (step I) 0 (unitClass I) = _
  rw [symbol_smul_moduleSymbol]
  apply congrArg (moduleSymbol (step I) k)
  apply Subtype.ext
  change x.val • I.mkQ 1 = _
  rw [← map_smul, smul_eq_mul, mul_one]

theorem onto : Function.Surjective (cyclic I) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨_,map_add _ a b⟩
  | of k a =>
    obtain ⟨⟨_,x,hx,rfl⟩,rfl⟩ := modulePrincipalSymbol_surjective (step I) k a
    exact ⟨_, cyclic_symbol I k ⟨x,hx⟩⟩

theorem good : IsGoodModuleFiltration (F σ) (step I) :=
  (isGoodModuleFiltration_iff _ _).mpr
    ⟨exhaustiveStep I, Module.Finite.of_surjective (cyclic I) (onto I)⟩

def initial : Ideal (AssociatedGraded (F σ)) :=
  Ideal.span {s | ∃ k, ∃ x : F σ k, x.val ∈ I ∧ symbol (F σ) k x = s}

theorem initial_le : initial I ≤ LinearMap.ker (cyclic I) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨k,x,hx,rfl⟩
  change cyclic I (symbol (F σ) k x) = 0
  rw [cyclic_symbol, moduleSymbol_eq_zero_iff]
  have he : I.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx
  change I.mkQ x.val ∈ modulePrev (step I) k
  rw [he]; exact Submodule.zero_mem _

/-- A representative whose class drops in order differs from an ideal element
by a lower order term. At degree zero the lower step is zero. -/
theorem symbol_mem (k : ℕ) (x : F σ k) (h : I.mkQ x ∈ modulePrev (step I) k) :
    symbol (F σ) k x ∈ initial I := by
  apply Ideal.subset_span
  cases k with
  | zero =>
    rw [modulePrev_zero, Submodule.mem_bot] at h
    exact ⟨0,x,(Submodule.Quotient.mk_eq_zero I).mp h,rfl⟩
  | succ k =>
    rw [modulePrev_succ] at h
    obtain ⟨y,hy,he⟩ := h
    let z : F σ (k+1) := ⟨y, monotone_F (Nat.le_succ k) hy⟩
    refine ⟨k+1, x-z, (Submodule.Quotient.eq I).mp (Eq.symm he), ?_⟩
    rw [map_sub, (symbol_eq_zero_iff _ z).mpr (by rw [prev_succ]; exact hy), sub_zero]

theorem ker_eq : LinearMap.ker (cyclic I) = initial I := by
  classical
  refine le_antisymm ?_ (initial_le I)
  intro s hs
  change s • moduleSymbol (step I) 0 (unitClass I) = 0 at hs
  rw [← DirectSum.sum_support_of s]
  apply (initial I).sum_mem
  intro k _
  obtain ⟨x,hx⟩ := principalSymbol_surjective (F σ) k (s k)
  have h := smul_moduleSymbol_apply_add (F σ) (step I) s k 0 (unitClass I)
  rw [hs, ← hx, gradedModuleSMul_principalSymbol] at h
  rw [← hx]
  apply symbol_mem I k x
  have hm := (modulePrincipalSymbol_eq_zero_iff (step I) _).mp h.symm
  change x.val • I.mkQ 1 ∈ modulePrev (step I) k at hm
  rwa [← map_smul, smul_eq_mul, mul_one] at hm

theorem annihilator_eq :
    Module.annihilator (AssociatedGraded (F σ)) (AssociatedGradedModule (step I)) = initial I := by
  rw [← ker_eq]
  ext s
  rw [Module.mem_annihilator, LinearMap.mem_ker]
  constructor
  · exact fun h => h (moduleSymbol (step I) 0 (unitClass I))
  · intro h m
    obtain ⟨r,rfl⟩ := onto I m
    change s • r • moduleSymbol (step I) 0 (unitClass I) = 0
    rw [smul_comm]
    exact (congrArg (fun z => r • z) h).trans (smul_zero _)

theorem radical_eq : characteristicRadical (F σ) (step I) = (initial I).radical := by
  rw [characteristicRadical_def, annihilator_eq]

/-- Obtain the usual direct-sum group before specializing to the Weyl quotient. -/
abbrev gradedGroup {M : Type} [AddCommGroup M] [Module ℂ M]
    (Γ : ℕ → Submodule ℂ M) : AddCommGroup (AssociatedGradedModule Γ) := inferInstance

local instance : AddCommGroup (AssociatedGradedModule (step I)) := gradedGroup (step I)

theorem support_characteristic :
    Module.supportDim (AssociatedGraded (F σ)) (AssociatedGradedModule (step I)) =
      ringKrullDim (AssociatedGraded (F σ) ⧸ characteristicRadical (F σ) (step I)) :=
  supportDim_associatedGradedModule_eq_ringKrullDim_quotient (good I)

theorem support_eq :
    Module.supportDim (AssociatedGraded (F σ)) (AssociatedGradedModule (step I)) =
      ringKrullDim (AssociatedGraded (F σ) ⧸ (initial I).radical) := by
  rw [support_characteristic, radical_eq]

end HGM.T5.DifferentialQuotient
