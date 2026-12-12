module

public import HGM.T5.DifferentialRadical
public import HGM.T5.TotalSymbol

@[expose] public section
noncomputable section
namespace HGM.T5.DifferentialComparison
open Algebra.Filtration DimensionBridge DifferentialRadical OrderComparison Symbols Integration
open DifferentialPBW (F grEquiv)
open DifferentialQuotient (gradedGroup)
attribute [local instance] OrderComparison.weylRing Integration.dRing
set_option maxHeartbeats 600000
variable {n : ℕ}

def planeMap : AssociatedGraded (F Bool) ≃+* Poly 0 :=
  (grEquiv.trans (MvPolynomial.renameEquiv ℂ
    (Equiv.prodCongr (Equiv.refl Bool) PlaneSymbol.index))).toRingEquiv

theorem plane_eval (z : Phase 0) (s : AssociatedGraded (F Bool)) :
    eval z (planeMap s) = PlaneSymbol.eval z (grEquiv s) := by
  let f := Equiv.prodCongr (Equiv.refl Bool) PlaneSymbol.index
  have h : (eval z).comp (MvPolynomial.rename f) = PlaneSymbol.eval z := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, eval, PlaneSymbol.eval,
      MvPolynomial.aeval_X]
    rcases i with ⟨(_|_),(_|_)⟩ <;> rfl
  exact DFunLike.congr_fun h (grEquiv s)

theorem plane_zeros (L : Ideal D2) :
    zeros eval (equations (planeIdeal L) planeMap) = char2 L := by
  ext z
  rw [mem_zeros]
  constructor
  · intro h a ha k p g
    let u : F Bool k := ⟨OrderComparison.read a, (PlaneSymbol.grade_symbol g).1⟩
    have e : a.op = planeEquiv u.val := Subtype.ext (read_act a).symm
    rw [PlaneSymbol.grade_gr e g, ← plane_eval]
    exact h k u (show planeEquiv u.val ∈ L from e ▸ ha)
  · intro h k u hu
    obtain ⟨a,p,e,g⟩ := (PlaneSymbol.mem_iff_grade k u.val).mp u.property
    rw [plane_eval, ← PlaneSymbol.grade_gr e g]
    exact h a (by rw [e]; exact hu) k p g

variable (B C : Form n)
abbrev totalMap (n : ℕ) : AssociatedGraded (F (IntegrationGrowth.Idx n)) ≃+* Poly n :=
  grEquiv.toRingEquiv

theorem total_zeros (K : Ideal (Weyl B C)) :
    zeros eval (equations (totalIdeal B C K) (totalMap n)) = characteristic B C K := by
  ext z
  rw [mem_zeros]
  constructor
  · intro h P hP k p g
    obtain ⟨a,rfl⟩ := (totalEquiv B C).surjective P
    let u : F _ k := ⟨a, (TotalSymbol.mem_iff_order B C k a).mpr ⟨p,g⟩⟩
    rw [TotalSymbol.order_gr (u := u) g]
    exact h k u hP
  · intro h k u hu
    obtain ⟨p,g⟩ := (TotalSymbol.mem_iff_order B C k u.val).mp u.property
    exact (TotalSymbol.order_gr g z).symm.trans (h _ hu k p g)

section Transport
variable {σ R : Type} [Ring R] (f : WeylAlgebra ℂ σ ≃+* R) (I : Ideal R)

theorem quotient_step (k : ℕ) (T : R → Prop)
    (ht : ∀ a, a ∈ F σ k ↔ T (f a)) (q : WeylAlgebra ℂ σ ⧸ pull f I) :
    q ∈ DifferentialQuotient.step (pull f I) k ↔
      ∃ r, T r ∧ I.mkQ r = quotient f I q := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨f a,(ht a).mp ha,rfl⟩
  · rintro ⟨r,hr,he⟩
    obtain ⟨a,rfl⟩ := f.surjective r
    exact ⟨a,(ht a).mpr hr,(quotient f I).injective he⟩
end Transport

theorem total_step (K : Ideal (Weyl B C)) (k : ℕ) (q : TotalSymbol.Alg n ⧸ totalIdeal B C K) :
    q ∈ DifferentialQuotient.step (totalIdeal B C K) k ↔
      ∃ P : Weyl B C, (∃ p, Order B C k P.val p) ∧
        K.mkQ P = quotient (totalEquiv B C).toRingEquiv K q :=
  quotient_step _ _ _ _ (TotalSymbol.mem_iff_order B C k) q

theorem plane_step (L : Ideal D2) (k : ℕ) (q : PlaneSymbol.A ⧸ planeIdeal L) :
    q ∈ DifferentialQuotient.step (planeIdeal L) k ↔
      ∃ P : D2, (∃ a : Word, ∃ p, a.op = P ∧ Grade k a p) ∧
        L.mkQ P = quotient planeEquiv.toRingEquiv L q :=
  quotient_step _ _ _ _ (PlaneSymbol.mem_iff_grade k) q

local instance {σ : Type} (I : Ideal (WeylAlgebra ℂ σ)) :
    AddCommGroup (AssociatedGradedModule (DifferentialQuotient.step I)) :=
  gradedGroup (DifferentialQuotient.step I)

def plane_coordinate (L : Ideal D2) :=
  coordinateEquiv _ _ (plane_zeros L)

def total_coordinate (K : Ideal (Weyl B C)) :=
  coordinateEquiv _ _ (total_zeros B C K)

theorem plane_support (L : Ideal D2) :
    Module.supportDim (AssociatedGraded (F Bool))
      (AssociatedGradedModule (DifferentialQuotient.step (planeIdeal L))) =
      Module.supportDim (Poly 0) (Coordinate (char2 L)) :=
  support_eq_coordinate _ _ (plane_zeros L)

theorem total_support (K : Ideal (Weyl B C)) :
    Module.supportDim (AssociatedGraded (F (IntegrationGrowth.Idx n)))
      (AssociatedGradedModule (DifferentialQuotient.step (totalIdeal B C K))) =
      Module.supportDim (Poly n) (Coordinate (characteristic B C K)) :=
  support_eq_coordinate _ _ (total_zeros B C K)

/-- Only the change from Bernstein growth to differential order remains. -/
def GrowthOrder {σ : Type} [Fintype σ] (I : Ideal (WeylAlgebra ℂ σ)) : Prop :=
  ∀ d : ℕ, Bernstein.Growth I d ↔
    Module.supportDim (AssociatedGraded (F σ))
      (AssociatedGradedModule (DifferentialQuotient.step I)) ≤ d

theorem plane_growth_iff (L : Ideal D2) :
    GrowthSupport (planeIdeal L) (char2 L) ↔ GrowthOrder (planeIdeal L) := by
  unfold GrowthSupport GrowthOrder
  rw [plane_support]

theorem total_growth_iff (K : Ideal (Weyl B C)) :
    GrowthSupport (totalIdeal B C K) (characteristic B C K) ↔
      GrowthOrder (totalIdeal B C K) := by
  unfold GrowthSupport GrowthOrder
  rw [total_support]

end HGM.T5.DifferentialComparison
