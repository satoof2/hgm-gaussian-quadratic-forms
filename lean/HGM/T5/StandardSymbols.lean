module

public import HGM.T5.PBWOrder

@[expose] public section
noncomputable section
namespace HGM.T5.StandardSymbols
open Algebra.Filtration DifferentialPBW DifferentialQuotient PBWOrder WeylAlgebra
variable {σ : Type} (I : Ideal (WeylAlgebra ℂ σ))
set_option maxHeartbeats 600000

/-- Keep the initial ideal itself, including possible nilpotents. -/
abbrev SymbolQuotient := AssociatedGraded (F σ) ⧸ initial I

def image (p : Pair σ) : SymbolQuotient I :=
  Ideal.Quotient.mk (initial I) (term p)

local instance : AddCommGroup (AssociatedGradedModule (step I)) := gradedGroup (step I)

def descend {A M : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
    (J : Ideal A) (f : A →ₗ[ℂ] M) (h : ∀ x ∈ J, f x = 0) :
    A ⧸ J →ₗ[ℂ] M :=
  (J.restrictScalars ℂ).liftQ f (fun {x} hx => h x hx)

/-- Transport a relation to the cyclic graded module. -/
def toGraded : SymbolQuotient I →ₗ[ℂ] AssociatedGradedModule (step I) :=
  let f : AssociatedGraded (F σ) →ₗ[ℂ] AssociatedGradedModule (step I) :=
    { toFun := cyclic I
      map_add' := map_add _
      map_smul' := fun r x => smul_assoc r x (moduleSymbol (step I) 0 (unitClass I)) }
  descend (initial I) f (fun _ h => initial_le I h)

def representative (p : Pair σ) : step I (ord p) :=
  ⟨q I p, universalPbwBasis ℂ σ p, basis_mem _ _ le_rfl, rfl⟩

theorem graded_image (p : Pair σ) :
    toGraded I (image I p) = moduleSymbol (step I) (ord p) (representative I p) :=
  cyclic_symbol I (ord p) ⟨universalPbwBasis ℂ σ p, basis_mem _ _ le_rfl⟩

def component (k : ℕ) : SymbolQuotient I →ₗ[ℂ] GradedModulePiece (step I) k :=
  (DirectSum.component ℂ ℕ (GradedModulePiece (step I)) k).comp (toGraded I)

theorem component_self (p : Pair σ) :
    component I (ord p) (image I p) =
      modulePrincipalSymbol (step I) (ord p) (representative I p) := by
  rw [component, LinearMap.comp_apply, graded_image, moduleSymbol_def,
    LinearMap.comp_apply, DirectSum.component.lof_self]

theorem component_other (k : ℕ) (r : Pair σ) (h : k ≠ ord r) :
    component I k (image I r) = 0 := by
  rw [component, LinearMap.comp_apply, graded_image, moduleSymbol_def,
    LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ h

variable [Fintype σ]

def reduce (p : Pair σ) (k : ℕ) (h : modulePrev (step I) k ≤ earlier I p) :
    GradedModulePiece (step I) k →ₗ[ℂ] ((WeylAlgebra ℂ σ ⧸ I) ⧸ earlier I p) :=
  ((modulePrev (step I) k).comap (step I k).subtype).mapQ
    (earlier I p) (step I k).subtype (fun _ hx => h hx)

/-- At the selected degree the lower filtration step already lies in
the span of strictly earlier PBW classes. -/
def detect (p : Pair σ) :
    SymbolQuotient I →ₗ[ℂ] ((WeylAlgebra ℂ σ ⧸ I) ⧸ earlier I p) :=
  (reduce I p (ord p) (prev_le I p)).comp (component I (ord p))

theorem detect_same (p r : Pair σ) (h : ord p = ord r) :
    detect I p (image I r) = (earlier I p).mkQ (q I r) := by
  unfold detect
  rw [LinearMap.comp_apply]
  generalize prev_le I p = hp
  revert hp
  rw [h]
  intro _
  rw [component_self]
  rfl

theorem detect_earlier {r p : Pair σ} (h : key r < key p) :
    detect I p (image I r) = 0 := by
  by_cases e : ord p = ord r
  · rw [detect_same I p r e]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (earlier_mem I h)
  · rw [detect, LinearMap.comp_apply, component_other I _ _ e, map_zero]

theorem independent {s : Set (Pair σ)} (hs : ∀ p ∈ s, ¬ Bad I p) :
    LinearIndependent ℂ (fun i : s => image I i.val) := by
  apply independent_of_max
  intro i hi
  have h : image I i.val ∈ LinearMap.ker (detect I i.val) := by
    refine Submodule.span_le.mpr ?_ hi
    rintro _ ⟨j,hj,rfl⟩
    exact detect_earlier I hj
  rw [LinearMap.mem_ker, detect_same I _ _ rfl] at h
  exact hs i.val i.property ((Submodule.Quotient.mk_eq_zero _).mp h)

end HGM.T5.StandardSymbols
