module

public import HGM.T5.OrderCommutator
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
set_option maxHeartbeats 1000000


/-! The order Rees ring and its associated graded quotient. -/
noncomputable section
namespace HGM.T5.Inheritance.Presentation
open Polynomial
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {R Z : Type} [Ring R] (S : Presentation R Z)

private theorem sumBound {ι : Type} {s : Finset ι} {f : ι → R} {d : ℤ}
    (h : ∀ i ∈ s, S.atMost d (f i)) : S.atMost d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (S.atMost d) (fun _ _ => S.sum) (.inl rfl) h

def rees : Subring R[X] where
  carrier := {p | ∀ n : ℕ, S.atMost n (p.coeff n)}
  zero_mem' := fun _ => .inl (by simp)
  one_mem' := by
    intro n
    rw [coeff_one]
    split
    · exact .inr ⟨0,by omega,_,S.one⟩
    · exact .inl rfl
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]; exact S.sum (hp n) (hq n)
  neg_mem' := by
    intro p hp n
    rw [coeff_neg]; exact S.minus (hp n)
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    apply S.sumBound
    intro ij hij
    have := Finset.mem_antidiagonal.mp hij
    exact S.mono (S.prod (hp ij.1) (hq ij.2)) (by omega)

/-- Quotienting by this ideal replaces each Fₙ by Fₙ/Fₙ₋₁. -/
def lower : Ideal S.rees where
  carrier := {p | ∀ n : ℕ, S.atMost ((n:ℤ)-1) (p.val.coeff n)}
  zero_mem' := fun _ => .inl (coeff_zero _)
  add_mem' := by
    intro p q hp hq n
    change S.atMost _ ((p.val+q.val).coeff n)
    rw [coeff_add]; exact S.sum (hp n) (hq n)
  smul_mem' := by
    intro p q hq n
    change S.atMost _ ((p.val*q.val).coeff n)
    rw [coeff_mul]
    apply S.sumBound
    intro ij hij
    have := Finset.mem_antidiagonal.mp hij
    exact S.mono (S.prod (p.property ij.1) (hq ij.2)) (by omega)

instance lowerTwoSided : S.lower.IsTwoSided where
  mul_mem_of_left := by
    intro p q hp n
    change S.atMost _ ((p.val*q.val).coeff n)
    rw [coeff_mul]
    apply S.sumBound
    intro ij hij
    have := Finset.mem_antidiagonal.mp hij
    exact S.mono (S.prod (hp ij.1) (q.property ij.2)) (by omega)

abbrev Gr := S.rees ⧸ S.lower

def homogeneous (n : ℕ) (x : R) (h : S.atMost n x) : S.rees :=
  ⟨monomial n x,by
    intro m
    rw [coeff_monomial,Finsupp.single_apply]
    split
    · subst m; exact h
    · exact .inl rfl⟩

open Classical in
def degreeOf (x : R) := Nat.find (S.bounded x)

theorem degreeBound (x : R) : S.atMost (S.degreeOf x) x := by
  classical
  exact Nat.find_spec (S.bounded x)

theorem degree_le {n : ℕ} {x : R} (h : S.atMost n x) : S.degreeOf x ≤ n := by
  classical
  exact Nat.find_min' (S.bounded x) h

def initial (x : R) : S.Gr :=
  Ideal.Quotient.mk S.lower (S.homogeneous _ x (S.degreeBound x))

/-- Maximize the span of a finite subset of the given family. This keeps the
generators homogeneous and supplies actual lifts in the original ideal. -/
private theorem finiteInitial [IsNoetherianRing S.Gr] (L : Ideal R) :
    ∃ T : Finset R, (∀ t ∈ T, t ∈ L) ∧ ∀ x ∈ L,
      S.initial x ∈ Submodule.span S.Gr (S.initial '' (T : Set R)) := by
  classical
  let I := fun T : Finset R => Submodule.span S.Gr (S.initial '' (T : Set R))
  let C := {J | ∃ T : Finset R, (∀ t ∈ T, t ∈ L) ∧ I T = J}
  have wf : WellFoundedGT (Submodule S.Gr S.Gr) := inferInstance
  obtain ⟨_,⟨T,hT,rfl⟩,hmax⟩ := wf.has_min C ⟨I ∅,∅,by simp,rfl⟩
  refine ⟨T,hT,fun x hx => ?_⟩
  have hle : I T ≤ I (insert x T) :=
    Submodule.span_mono (Set.image_mono (by simp))
  have hmem : I (insert x T) ∈ C := by
    refine ⟨_,?_,rfl⟩
    simp only [Finset.forall_mem_insert]
    exact ⟨hx,hT⟩
  have he := le_of_eq (hle.eq_of_not_lt (hmax _ hmem)).symm
  exact he (Submodule.subset_span ⟨x,by simp,rfl⟩)

private theorem productCoeff (p : S.rees) (x : R) (n : ℕ) :
    ∃ a : R, S.atMost n a ∧
      (p.val * monomial (S.degreeOf x) x).coeff n = a*x := by
  by_cases h : S.degreeOf x ≤ n
  · refine ⟨p.val.coeff (n-S.degreeOf x),S.mono (p.property _) (by omega),?_⟩
    simpa only [Nat.sub_add_cancel h] using
      coeff_mul_monomial p.val (S.degreeOf x) (n-S.degreeOf x) x
  · refine ⟨0,.inl rfl,?_⟩
    rw [zero_mul,coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have := Finset.mem_antidiagonal.mp hij
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (show S.degreeOf x ≠ ij.2 by omega),mul_zero]

private theorem reduceTop {T : Finset R} {x : R}
    (hx : S.initial x ∈ Submodule.span S.Gr (S.initial '' (T : Set R))) :
    ∃ f : R → R, (∀ t ∈ T, S.atMost (S.degreeOf x) (f t)) ∧
      S.atMost ((S.degreeOf x : ℤ)-1) (x - ∑ t ∈ T, f t * t) := by
  classical
  rw [Set.image_eq_range] at hx
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.Gr).mp hx
  choose p hp using fun t => Ideal.Quotient.mk_surjective (c t)
  let q := fun t : T => p t * S.homogeneous _ t.val (S.degreeBound t.val)
  have eq : S.initial x = Ideal.Quotient.mk S.lower (∑ t : T, q t) := by
    rw [map_sum,← hc]
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_eq_mul,← hp t]
    exact (map_mul _ _ _).symm
  let n := S.degreeOf x
  have low := (Ideal.Quotient.eq.mp eq : _ ∈ S.lower)
  have hn := (show ∀ i : ℕ, S.atMost ((i:ℤ)-1)
      ((S.homogeneous _ x (S.degreeBound x) - ∑ t : T, q t).val.coeff i) from low) n
  change S.atMost _ ((monomial n x - (∑ t : T, q t).val).coeff n) at hn
  rw [coeff_sub,coeff_monomial,Finsupp.single_eq_same,show (∑ t : T, q t).val =
    ∑ t : T, (q t).val from map_sum S.rees.subtype q _,finsetSum_coeff] at hn
  choose a ha he using fun t : T => S.productCoeff (p t) t.val n
  let f := fun t : R => if h : t ∈ T then a ⟨t,h⟩ else 0
  refine ⟨f,fun t h => by simpa only [f,dite_eq_left h] using ha ⟨t,h⟩,?_⟩
  rw [← Finset.sum_attach]
  have e : (∑ t : T, (q t).val.coeff n) = ∑ t ∈ T.attach, f t.val * t.val := by
    apply Finset.sum_congr rfl
    intro t _
    rw [show f t.val = a t by simp [f]]
    exact he t
  rw [e] at hn
  exact hn

/-- Left Noetherianity of the associated graded ring suffices. -/
theorem finiteBasisOfGr [IsNoetherianRing S.Gr] : S.FiniteBasis := by
  intro L
  obtain ⟨T,hT,span⟩ := S.finiteInitial L
  refine ⟨T,hT,?_⟩
  have rep (n : ℕ) (x : R) (hx : x ∈ L) (hd : S.atMost n x) :
      ∃ f : R → R, (∀ t ∈ T, S.atMost n (f t)) ∧ x = ∑ t ∈ T, f t * t := by
    induction n generalizing x with
    | zero =>
      obtain ⟨f,hf,hl⟩ := S.reduceTop (span x hx)
      have he := S.degree_le hd
      refine ⟨f,fun t h => S.mono (hf t h) (by omega),sub_eq_zero.mp ?_⟩
      rcases hl with h|⟨i,hi,_⟩
      · exact h
      · omega
    | succ n ih =>
      obtain ⟨f,hf,hl⟩ := S.reduceTop (span x hx)
      have he := S.degree_le hd
      have hm : x - ∑ t ∈ T, f t * t ∈ L := L.sub_mem hx (L.sum_mem
        fun t h => L.mul_mem_left _ (hT t h))
      obtain ⟨g,hg,eg⟩ := ih _ hm (S.mono hl (by omega))
      refine ⟨fun t => f t + g t,fun t h =>
        S.sum (S.mono (hf t h) (by omega)) (S.mono (hg t h) (by omega)),?_⟩
      simp_rw [add_mul,Finset.sum_add_distrib,← eg]
      abel
  intro d x hx hd
  rcases hd with rfl|⟨n,hn,p,hp⟩
  · exact ⟨fun _ => 0,fun _ _ => .inl rfl,by simp⟩
  obtain ⟨f,hf,e⟩ := rep n x hx (.inr ⟨n,le_rfl,p,hp⟩)
  exact ⟨f,fun t h => S.mono (hf t h) hn,e⟩

end HGM.T5.Inheritance.Presentation
