module

public import HGM.T5.TotalGrowth
public import HGM.T5.PlaneGrowth

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Integration OrderComparison Algebra.Filtration
open scoped ENat

variable {n : ℕ} {σ : Type} [Fintype σ] (B C : Form n)

local instance (I : Ideal (WeylAlgebra ℂ σ)) :
    AddCommGroup (AssociatedGradedModule (DifferentialQuotient.step I)) :=
  DifferentialQuotient.gradedGroup (DifferentialQuotient.step I)

/-- For a proper ideal, the maximal patch produces an attained growth exponent. -/
theorem least_coordinate (I : Ideal (WeylAlgebra ℂ σ)) {S : Set (Phase n)}
    (hi : I ≠ ⊤) (hc : 0 < Fintype.card σ) (he : zeros eval (vanishing eval S) = S)
    (hg : GrowthSupport I S) :
    ∃ d : ℕ, IsLeast {m | Bernstein.Growth I m} d ∧
      Module.supportDim (Poly n) (Coordinate S) = d := by
  have h := compare_of_support I (prime_case n) he hg
  have hn := patch_zero.mp (patch_down (patch_lower I h hi hc) (Nat.zero_le _))
  obtain ⟨d,hd⟩ := dimension_exists hn
  have hl := (least_iff I h hn).mpr hd
  exact ⟨d,hl,(least_support I hi hc (prime_case n) he hg).mp hl⟩

theorem total_least (K : Ideal (Weyl B C)) (hk : K ≠ ⊤) :
    ∃ d : ℕ, IsLeast {m | Bernstein.Growth (totalIdeal B C K) m} d ∧
      Module.supportDim (AssociatedGraded (DifferentialPBW.F (IntegrationGrowth.Idx n)))
        (AssociatedGradedModule (DifferentialQuotient.step (totalIdeal B C K))) = d := by
  rw [DifferentialComparison.total_support]
  apply least_coordinate _ _ (Fintype.card_pos) (total_algebraic B C K) (total_growth_support B C K)
  intro he
  have hm := (Ideal.eq_top_iff_one _).mp he
  change totalEquiv B C 1 ∈ K at hm
  rw [map_one] at hm
  exact hk ((Ideal.eq_top_iff_one K).mpr hm)

theorem plane_least (L : Ideal D2) (hl : L ≠ ⊤) :
    ∃ d : ℕ, IsLeast {m | Bernstein.Growth (planeIdeal L) m} d ∧
      Module.supportDim (AssociatedGraded (DifferentialPBW.F Bool))
        (AssociatedGradedModule (DifferentialQuotient.step (planeIdeal L))) = d := by
  rw [DifferentialComparison.plane_support]
  apply least_coordinate _ _ Fintype.card_pos (plane_algebraic L) (plane_growth_support L)
  intro he
  have hm := (Ideal.eq_top_iff_one _).mp he
  change planeEquiv 1 ∈ L at hm
  rw [map_one] at hm
  exact hl ((Ideal.eq_top_iff_one L).mpr hm)

theorem empty_support (n : ℕ) :
    Module.supportDim (Poly n) (Coordinate (∅ : Set (Phase n))) = ⊥ := by
  unfold Coordinate
  rw [Module.supportDim_quotient_eq_ringKrullDim,
    show vanishing eval (∅ : Set (Phase n)) = ⊤ by simp [vanishing],
    ringKrullDim_eq_bot_of_subsingleton]

theorem total_zero_support :
    Module.supportDim (AssociatedGraded (DifferentialPBW.F (IntegrationGrowth.Idx n)))
      (AssociatedGradedModule (DifferentialQuotient.step (totalIdeal B C ⊤))) = ⊥ := by
  rw [DifferentialComparison.total_support, char_top, empty_support]

theorem plane_zero_support :
    Module.supportDim (AssociatedGraded (DifferentialPBW.F Bool))
      (AssociatedGradedModule (DifferentialQuotient.step (planeIdeal ⊤))) = ⊥ := by
  rw [DifferentialComparison.plane_support, plane_top, empty_support]

theorem plane_inheritance : PlaneClosed :=
  planeClosed (plane_comparison (prime_case 0) plane_growth)

open HGM.Normal GA Push
open scoped RealInnerProductSpace

theorem theorem5_one_of_oaku {k : ℕ} (s : Spectrum k)
    (b : OrthonormalBasis (Index s) ℝ (Space s))
    (alg : Oaku (ident (N s)) (diag s)) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) :=
  Integration.theorem5_one s b alg (total_subClosed _ _) plane_inheritance

theorem theorem5_one_via_oaku {k : ℕ} (s : Spectrum k)
    (b : OrthonormalBasis (Index s) ℝ (Space s)) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) :=
  theorem5_one_of_oaku s b (total_oaku _ _)

theorem corollary5_via_oaku (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric)
    (pos : ∀ w ≠ 0, 0 < ⟪w,B w⟫) :
    HolDist (regular (complex_local (local_cdf (forms_smooth B C).continuous))) :=
  Integration.corollary5 (total_oaku B C) hB hC pos

end HGM.T5.DimensionBridge
