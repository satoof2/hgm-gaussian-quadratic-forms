module

public import HGM.T5.FilteredRank
public import HGM.T5.GrowthUpper
public import HGM.T5.DifferentialComparison

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Integration OrderComparison

theorem plane_size : FilteredRank.PreservesSize (n := 0)
    (DifferentialPBW.grEquiv.trans (MvPolynomial.renameEquiv ℂ
      (Equiv.prodCongr (Equiv.refl Bool) PlaneSymbol.index))) :=
  FilteredRank.rename_size _

theorem plane_lower (L : Ideal D2) {d : ℕ}
    (h : Upper (char2 L) d) : Bernstein.Growth (planeIdeal L) d := by
  by_cases hl : L = ⊤
  · subst L
    have he : planeIdeal ⊤ = ⊤ := by ext; exact iff_of_true (by trivial) (by trivial)
    rw [he]
    rw [plane_top] at h
    exact (compare_zero Bool 0 d).mpr h
  have hi : planeIdeal L ≠ ⊤ := by
    intro he
    have hm := (Ideal.eq_top_iff_one _).mp he
    change planeEquiv 1 ∈ L at hm
    rw [map_one] at hm
    exact hl ((Ideal.eq_top_iff_one L).mpr hm)
  apply FilteredRank.growth (planeIdeal L) _ plane_size hi
  rw [← DifferentialComparison.plane_zeros L] at h
  exact h

theorem plane_growth_support (L : Ideal D2) :
    GrowthSupport (planeIdeal L) (char2 L) := by
  intro d
  rw [← algebraic_upper (plane_algebraic L)]
  exact ⟨plane_upper L, plane_lower L⟩

theorem plane_growth : PlaneGrowth := fun L _ => plane_growth_support L

theorem plane_growth_order (L : Ideal D2) :
    DifferentialComparison.GrowthOrder (planeIdeal L) :=
  (DifferentialComparison.plane_growth_iff L).mp (plane_growth_support L)

end HGM.T5.DimensionBridge
