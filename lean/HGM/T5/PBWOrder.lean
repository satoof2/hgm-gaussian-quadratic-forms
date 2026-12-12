module

public import HGM.T5.DifferentialSymbol
public import HGM.T5.DifferentialQuotient
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Data.Finsupp.Lex

@[expose] public section
noncomputable section
namespace HGM.T5.PBWOrder
open DifferentialPBW WeylAlgebra Algebra.Filtration

variable {σ : Type}

def ord (p : Pair σ) := p.2.degree
def size (p : Pair σ) := p.1.degree + p.2.degree

@[simp] theorem ord_add (p r : Pair σ) : ord (p+r) = ord p + ord r :=
  map_add _ _ _

@[simp] theorem size_add (p r : Pair σ) : size (p+r) = size p + size r := by
  simp only [size, Prod.fst_add, Prod.snd_add, map_add]
  ac_rfl

variable [Fintype σ]

/-- Choose an enumeration only for breaking ties. Keep the componentwise
order on pairs available for Dickson's lemma. -/
def enumerate : Pair σ ≃+ (Fin (Fintype.card (Bool × σ)) →₀ ℕ) :=
  splitExp.symm.trans (Finsupp.domCongr (Fintype.equivFin _))

def key (p : Pair σ) :=
  toLex (ord p, toLex (size p, toLex (enumerate p)))

theorem key_injective : Function.Injective (key (σ := σ)) := by
  intro p r h
  exact enumerate.injective (congrArg (fun x => ofLex (ofLex (ofLex x).2).2) h)

@[instance_reducible] def order (σ : Type) [Fintype σ] : LinearOrder (Pair σ) :=
  LinearOrder.lift' key key_injective

theorem wf : WellFounded (fun p r : Pair σ => key p < key r) :=
  InvImage.wf key wellFounded_lt

variable {p r : Pair σ}

theorem key_lt_iff : key p < key r ↔
    ord p < ord r ∨ ord p = ord r ∧
      (size p < size r ∨ size p = size r ∧ toLex (enumerate p) < toLex (enumerate r)) := by
  simp only [key, Prod.Lex.toLex_lt_toLex]

theorem ord_le (h : key p < key r) : ord p ≤ ord r :=
  (key_lt_iff.mp h).elim le_of_lt (fun e => e.1.le)

theorem size_le (h : key p < key r) (he : ord p = ord r) : size p ≤ size r :=
  ((key_lt_iff.mp h).resolve_left he.not_lt).2.elim le_of_lt (fun e => e.1.le)

theorem key_add (a : Pair σ) (h : key p < key r) : key (a+p) < key (a+r) := by
  rw [key_lt_iff, ord_add, ord_add, size_add, size_add, map_add enumerate, map_add enumerate]
  rcases key_lt_iff.mp h with h | ⟨e,h | ⟨f,h⟩⟩
  · exact .inl (Nat.add_lt_add_left h _)
  · exact .inr ⟨congrArg _ e, .inl (Nat.add_lt_add_left h _)⟩
  · exact .inr ⟨congrArg _ e, .inr ⟨congrArg _ f, add_lt_add_right h (toLex (enumerate a))⟩⟩

variable (I : Ideal (WeylAlgebra ℂ σ))

def q (p : Pair σ) := I.mkQ (universalPbwBasis ℂ σ p)

def earlier (p : Pair σ) : Submodule ℂ (WeylAlgebra ℂ σ ⧸ I) :=
  Submodule.span ℂ (q I '' {r | key r < key p})

def Bad (p : Pair σ) : Prop := q I p ∈ earlier I p

theorem earlier_mem (h : key r < key p) : q I r ∈ earlier I p :=
  Submodule.subset_span ⟨r,h,rfl⟩

theorem step_le {k : ℕ} (h : k < ord p) : DifferentialQuotient.step I k ≤ earlier I p := by
  unfold DifferentialQuotient.step F
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
  exact earlier_mem I (key_lt_iff.mpr (.inl (lt_of_le_of_lt hr h)))

theorem prev_le (p : Pair σ) :
    modulePrev (DifferentialQuotient.step I) (ord p) ≤ earlier I p := by
  cases e : ord p with
  | zero => rw [modulePrev_zero]; exact bot_le
  | succ k => rw [modulePrev_succ]; exact step_le I (by omega)

/-- A maximal nonzero term suffices. The same criterion can be applied
to the images of these monomials in the associated graded quotient. -/
theorem independent_of_max {M : Type} [AddCommGroup M] [Module ℂ M]
    {s : Set (Pair σ)} (v : s → M)
    (separate : ∀ i : s, v i ∉ Submodule.span ℂ (v '' {j | key j.val < key i.val})) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro t c h j hj
  by_contra hn
  let u := t.filter (fun i => c i ≠ 0)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image u (fun i => key i.val)
    ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩
  let W := Submodule.span ℂ (v '' {k | key k.val < key i.val})
  have hu : ∑ k ∈ u, c k • v k = 0 := by
    rw [← h]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hku
    have hz : c k = 0 := by
      by_contra he
      exact hku (Finset.mem_filter.mpr ⟨hk,he⟩)
    rw [hz,zero_smul]
  have he : ∑ k ∈ u.erase i, c k • v k ∈ W := by
    apply Submodule.sum_mem
    intro k hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    have hlt : key k.val < key i.val :=
      lt_of_le_of_ne (hm k hk) (fun e => hne (Subtype.ext (key_injective e)))
    exact W.smul_mem _ (Submodule.subset_span ⟨k,hlt,rfl⟩)
  apply separate i
  apply (W.smul_mem_iff (Finset.mem_filter.mp hi).2).mp
  rw [← Finset.sum_erase_add _ _ hi] at hu
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hu)]
  exact W.neg_mem he

/-- Independence holds for any family of standard indices, even infinite ones. -/
theorem standard_independent {s : Set (Pair σ)} (hs : ∀ p ∈ s, ¬ Bad I p) :
    LinearIndependent ℂ (fun i : s => q I i.val) := by
  apply independent_of_max
  intro i hi
  apply hs i.val i.property
  exact Submodule.span_le.mpr (by
    rintro _ ⟨j,hj,rfl⟩
    exact earlier_mem I hj) hi

end HGM.T5.PBWOrder
