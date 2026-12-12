module

public import HGM.T5.FilteredRank
public import HGM.T5.GrowthUpper
public import HGM.T5.DifferentialComparison

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Integration OrderComparison

variable {n : ℕ} (B C : Form n)

/-- The converse to total_upper, including the zero cyclic quotient. -/
theorem total_lower (K : Ideal (Weyl B C)) {d : ℕ}
    (h : Upper (characteristic B C K) d) : Bernstein.Growth (totalIdeal B C K) d := by
  by_cases hk : K = ⊤
  · subst K
    have he : totalIdeal B C ⊤ = ⊤ := by ext; exact iff_of_true (by trivial) (by trivial)
    rw [he]
    rw [char_top] at h
    exact (compare_zero (IntegrationGrowth.Idx n) n d).mpr h
  have hi : totalIdeal B C K ≠ ⊤ := by
    intro he
    have hm := (Ideal.eq_top_iff_one _).mp he
    change totalEquiv B C 1 ∈ K at hm
    rw [map_one] at hm
    exact hk ((Ideal.eq_top_iff_one K).mpr hm)
  apply FilteredRank.growth (totalIdeal B C K) _ (FilteredRank.total_size n) hi
  rw [← DifferentialComparison.total_zeros B C K] at h
  exact h

theorem total_growth_support (K : Ideal (Weyl B C)) :
    GrowthSupport (totalIdeal B C K) (characteristic B C K) := by
  intro d
  rw [← algebraic_upper (total_algebraic B C K)]
  exact ⟨total_upper B C K, total_lower B C K⟩

theorem total_growth : TotalGrowth B C := fun K _ => total_growth_support B C K

theorem total_growth_order (K : Ideal (Weyl B C)) :
    DifferentialComparison.GrowthOrder (totalIdeal B C K) :=
  (DifferentialComparison.total_growth_iff B C K).mp (total_growth_support B C K)

theorem total_compare : TotalComparison B C :=
  fun K _ => ⟨total_upper B C K, total_lower B C K⟩

theorem total_bernstein : Symbols.Bernstein B C :=
  bernstein_of_growth B C (total_growth B C)

theorem source_dimension_of_symm
    (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) :
    Dimension (characteristic B C (I B C)) (n+2) :=
  Symbols.holonomic B C hB hC (total_bernstein B C)

/-- The source estimate suffices, since the integrated quotient already
has the required Bernstein bound by integration_of_growth. -/
theorem total_oaku : Integration.Oaku B C :=
  oaku_of_source_bound B C (fun K => total_lower B C K)

theorem total_subClosed : Integration.SubClosed B C :=
  subClosed B C (total_compare B C)

end HGM.T5.DimensionBridge
