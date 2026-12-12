module

public import HGM.T5.WeightedReduction
public import HGM.T5.Bernstein
import all HGM.T5.Bernstein

@[expose] public section
noncomputable section
namespace HGM.T5.PBWOrder
open DifferentialPBW WeylAlgebra Module

variable {σ : Type} [Fintype σ] (I : Ideal (WeylAlgebra ℂ σ))

def standard (M : ℕ) : Set (Pair σ) := {p | ¬ Bad I p ∧ size p ≤ M}

theorem standard_finite (M : ℕ) : (standard I M).Finite := by
  apply ((Finsupp.finite_of_degree_le (σ := σ) M).prod
    (Finsupp.finite_of_degree_le (σ := σ) M)).subset
  rintro p ⟨_,h⟩
  exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩

def N (M : ℕ) := (standard I M).ncard

def standardSpan (M : ℕ) : Submodule ℂ (WeylAlgebra ℂ σ ⧸ I) :=
  Submodule.span ℂ (Set.range fun i : standard I M => q I i.val)

/-- Induct with a fixed target space, so each reduction stays in that space. -/
theorem reduce {C : ℕ} (hC : ∀ p, Bad I p → q I p ∈ cut I C p)
    (M : ℕ) (W : Submodule ℂ (WeylAlgebra ℂ σ ⧸ I))
    (hs : ∀ r, ¬ Bad I r → weight C r ≤ M → q I r ∈ W)
    (p : Pair σ) (hp : weight C p ≤ M) : q I p ∈ W := by
  revert hp
  refine wf.induction (C := fun r => weight C r ≤ M → q I r ∈ W) p ?_
  intro r ih hr
  by_cases h : Bad I r
  · have le : cut I C r ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,⟨ha,hw⟩,rfl⟩
      exact ih a ha (hw.trans hr)
    exact le (hC r h)
  · exact hs r h hr

/-- Each cyclic monomial reduces to standard ones without increasing the weight. -/
theorem weighted_span {C : ℕ} (hC : ∀ p, Bad I p → q I p ∈ cut I C p) (p : Pair σ) :
    q I p ∈ Submodule.span ℂ (q I '' {r | ¬ Bad I r ∧ weight C r ≤ weight C p}) :=
  by
    refine reduce I hC (weight C p) _ ?_ p le_rfl
    intro r hr hw
    exact Submodule.subset_span ⟨r,⟨hr,hw⟩,rfl⟩

theorem step_le_span {C : ℕ} (hC : ∀ p, Bad I p → q I p ∈ cut I C p) (m : ℕ) :
    Bernstein.step I m ≤ standardSpan I ((C+1)*m) := by
  unfold Bernstein.step
  rw [bernsteinFiltration_def,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨α,β,h,rfl⟩,rfl⟩
  rw [← universalPbwBasis_apply ℂ (α,β)]
  refine reduce I hC ((C+1)*m) _ ?hs (α,β) ?hw
  case hw =>
    change size (α,β) ≤ m at h
    have ho : ord (α,β) ≤ m := (Nat.le_add_left _ _).trans h
    rw [Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add h (Nat.mul_le_mul_left C ho)
  case hs =>
    intro r hr hw
    exact Submodule.subset_span ⟨⟨r,hr,(Nat.le_add_right _ _).trans hw⟩,rfl⟩

theorem standardSpan_rank (M : ℕ) : finrank ℂ (standardSpan I M) = N I M := by
  let := (standard_finite I M).fintype
  unfold standardSpan N
  rw [finrank_span_eq_card (standard_independent I (s := standard I M) (fun _ h => h.1)),
    Set.fintypeCard_eq_ncard]

/-- The dilation depends only on the ideal and works at every Bernstein degree. -/
theorem rank_bound : ∃ A : ℕ, 1 ≤ A ∧ ∀ m, finrank ℂ (Bernstein.step I m) ≤ N I (A*m) := by
  obtain ⟨C,hC⟩ := uniform I
  refine ⟨C+1,by omega,fun m => ?_⟩
  let M := (C+1)*m
  let := (standard_finite I M).fintype
  have : Module.Finite ℂ (standardSpan I M) := by
    unfold standardSpan
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  exact (Submodule.finrank_mono (step_le_span I hC m)).trans (standardSpan_rank I M).le

end HGM.T5.PBWOrder
