module

public import HGM.T5.StandardSpan
public import HGM.T5.StandardSymbols
public import HGM.T5.DifferentialRadical
public import HGM.T5.CoordinateGrowth
import all HGM.T5.Bernstein

@[expose] public section
noncomputable section
namespace HGM.T5.FilteredRank
open Algebra.Filtration DifferentialQuotient DifferentialRadical DimensionBridge PBWOrder Module
open DifferentialPBW (F Pair term)
set_option maxHeartbeats 600000
variable {σ : Type} {n : ℕ} (I : Ideal (WeylAlgebra ℂ σ))
  (e : AssociatedGraded (F σ) ≃ₐ[ℂ] Poly n)

/-- Allow a relabeling of coordinates, including the plane with no vertical indices. -/
def PreservesSize : Prop :=
  ∀ p : Pair σ, ∃ a : Vars n →₀ ℕ, a.degree = size p ∧ e (term p) = MvPolynomial.monomial a 1

theorem initial_ne_top (hi : I ≠ ⊤) : initial I ≠ ⊤ := by
  intro h
  let x : F σ 0 := ⟨1, SetLike.one_mem_graded _⟩
  have hx : symbol (F σ) 0 x ∈ initial I := by rw [h]; trivial
  have hz := initial_le I hx
  rw [LinearMap.mem_ker, cyclic_symbol, moduleSymbol_eq_zero_iff, modulePrev_zero,
    Submodule.mem_bot] at hz
  exact hi ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp hz))

theorem equations_ne_top (hi : I ≠ ⊤) : equations I e.toRingEquiv ≠ ⊤ := by
  intro h
  apply initial_ne_top I hi
  change (initial I).map e.toRingEquiv = ⊤ at h
  rw [← (initial I).comap_map_of_bijective _ e.toRingEquiv.bijective, h, Ideal.comap_top]

abbrev proj := Ideal.Quotient.mkₐ ℂ (equations I e.toRingEquiv)

def transport : StandardSymbols.SymbolQuotient I ≃ₐ[ℂ] (Poly n ⧸ equations I e.toRingEquiv) :=
  Ideal.quotientEquivAlg (initial I) _ e rfl

section Counting
variable [Fintype σ]

theorem independent (M : ℕ) :
    LinearIndependent ℂ (fun p : standard I M => proj I e (e (term p.val))) := by
  have h := StandardSymbols.independent I (s := standard I M) (fun _ hp => hp.1)
  exact h.map' (transport I e).toLinearMap (LinearMap.ker_eq_bot.mpr (transport I e).injective)

omit [Fintype σ] in
theorem pieces_finite (M : ℕ) : Module.Finite ℂ (pieces (proj I e) M) := by
  apply Module.Finite.span_of_finite
  exact ((Finsupp.finite_of_degree_le (σ := Vars n) M).image
    (fun a => proj I e (MvPolynomial.monomial a 1))).subset (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,ha,rfl⟩)

theorem count_le (he : PreservesSize e) (M : ℕ) :
    N I M ≤ finrank ℂ (pieces (proj I e) M) := by
  let := (standard_finite I M).fintype
  let v := fun p : standard I M => proj I e (e (term p.val))
  have hv : Submodule.span ℂ (Set.range v) ≤ pieces (proj I e) M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    obtain ⟨a,ha,h⟩ := he p.val
    exact Submodule.subset_span ⟨a,ha.le.trans p.property.2,congrArg (proj I e) h.symm⟩
  have := pieces_finite I e M
  have hh := Submodule.finrank_mono hv
  unfold v at hh
  rw [finrank_span_eq_card (independent I e M), Set.fintypeCard_eq_ncard] at hh
  exact hh

theorem rank_le (he : PreservesSize e) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ m, finrank ℂ (Bernstein.step I m) ≤
      finrank ℂ (pieces (proj I e) (A*m)) := by
  obtain ⟨A,hA,hr⟩ := rank_bound I
  exact ⟨A,hA,fun m => (hr m).trans (count_le I e he _)⟩

theorem growth (he : PreservesSize e) (hi : I ≠ ⊤) {d : ℕ}
    (h : Upper (zeros eval (equations I e.toRingEquiv)) d) : Bernstein.Growth I d := by
  obtain ⟨A,hA,hr⟩ := rank_le I e he
  obtain ⟨C,hC⟩ := quotient_growth _ (equations_ne_top I e hi) h
  refine ⟨C * A^d,0,fun m _ => ?_⟩
  refine (hr m).trans ((hC (A*m)).2.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add, mul_one]; omega) _)

end Counting

open DifferentialPBW (splitExp grEquiv split_false split_true)

theorem split_size (a : Bool × σ →₀ ℕ) : size (splitExp a) = a.degree := by
  classical
  induction a using Finsupp.induction with
  | zero => simp [size]
  | single_add i k a _ _ ih =>
    rw [map_add, size_add, ih, map_add, Finsupp.degree_single]
    congr 1
    rcases i with ⟨(_|_),i⟩
    · have h : splitExp (Finsupp.single (false,i) k) = (Finsupp.single i k,0) := by
        ext j <;> simp [split_false, split_true, Finsupp.single_apply]
      simp [h,size]
    · have h : splitExp (Finsupp.single (true,i) k) = (0,Finsupp.single i k) := by
        ext j <;> simp [split_false, split_true, Finsupp.single_apply]
      simp [h,size]

theorem gr_term (p : Pair σ) :
    grEquiv (term p) = MvPolynomial.monomial (splitExp.symm p) 1 := by
  rw [term, DifferentialPBW.gr_symbol, DifferentialPBW.slice_basis, ite_eq_left rfl]

theorem total_size (n : ℕ) : PreservesSize (n := n) grEquiv := by
  intro p
  exact ⟨splitExp.symm p, by rw [← split_size, AddEquiv.apply_symm_apply], gr_term p⟩

theorem rename_size (f : Bool × σ ≃ Vars n) :
    PreservesSize (n := n) (grEquiv.trans (MvPolynomial.renameEquiv ℂ f)) := by
  intro p
  refine ⟨(splitExp.symm p).mapDomain f, ?_, ?_⟩
  · rw [Finsupp.degree_mapDomain, ← split_size, AddEquiv.apply_symm_apply]
  · rw [AlgEquiv.trans_apply, gr_term, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]

end HGM.T5.FilteredRank
