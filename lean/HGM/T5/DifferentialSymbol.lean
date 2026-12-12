module

public import HGM.T5.DifferentialFiltration
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
noncomputable section
namespace HGM.T5.DifferentialPBW
open WeylAlgebra Algebra.Filtration
variable {σ : Type}
abbrev Pair (σ : Type) := (σ →₀ ℕ) × (σ →₀ ℕ)
abbrev Poly (σ : Type) := MvPolynomial (Bool × σ) ℂ
local notation "B" => universalPbwBasis ℂ σ

def splitExp : (Bool × σ →₀ ℕ) ≃+ Pair σ :=
  (Finsupp.domCongr (Equiv.boolProdEquivSum σ)).trans Finsupp.sumFinsuppAddEquivProdFinsupp

def term (p : Pair σ) : AssociatedGraded (F σ) :=
  symbol (F σ) p.2.degree ⟨B p, basis_mem p.1 p.2 le_rfl⟩

theorem term_eq (p : Pair σ) (k : ℕ) (h : p.2.degree = k) :
    term p = symbol (F σ) k ⟨B p, basis_mem _ _ h.le⟩ := by subst k; rfl

theorem term_zero : term (0 : Pair σ) = 1 := by
  rw [term_eq 0 0 (map_zero _), ← symbol_one (F σ)]
  exact congrArg _ (Subtype.ext (by simp))

theorem term_add (p q : Pair σ) : term (p + q) = term p * term q := by
  unfold term
  rw [symbol_mul_symbol]
  generalize_proofs h1 h2 h3
  have e : (p + q).2.degree = p.2.degree + q.2.degree := map_add _ _ _
  revert h1
  rw [e]
  intro h
  symm
  rw [← sub_eq_zero, ← map_sub, symbol_eq_zero_iff]
  exact basis_product p.1 p.2 q.1 q.2 le_rfl le_rfl

def assemble : Poly σ →ₐ[ℂ] AssociatedGraded (F σ) :=
  AddMonoidAlgebra.lift ℂ _ (Bool × σ →₀ ℕ)
    { toFun := fun x => term (splitExp x.toAdd)
      map_one' := by change term (splitExp 0) = _; rw [map_zero, term_zero]
      map_mul' := fun x y => by
        change term (splitExp (x.toAdd + y.toAdd)) = _
        rw [map_add, term_add] }

theorem assemble_monomial (a : Bool × σ →₀ ℕ) (r : ℂ) :
    assemble (MvPolynomial.monomial a r) = r • term (splitExp a) :=
  AddMonoidAlgebra.lift_single _ a r

/-- Retain precisely the PBW coefficients of differential degree k. -/
def slice (k : ℕ) : WeylAlgebra ℂ σ →ₗ[ℂ] Poly σ :=
  (B).constr ℂ fun p => if p.2.degree = k then MvPolynomial.monomial (splitExp.symm p) 1 else 0

theorem slice_basis (k : ℕ) (p : Pair σ) :
    slice k (B p) = if p.2.degree = k then MvPolynomial.monomial (splitExp.symm p) 1 else 0 :=
  Module.Basis.constr_basis _ _ _ _

theorem slice_lower (k : ℕ) {w : WeylAlgebra ℂ σ} (h : w ∈ prev (F σ) k) :
    slice k w = 0 := by
  cases k with
  | zero => simp at h; simp [h]
  | succ k =>
    rw [prev_succ] at h
    unfold F at h
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ x y => by
      rw [map_add, x, y, add_zero]) (fun _ _ _ x => by rw [map_smul, x, smul_zero]) h
    rintro _ ⟨p, hp, rfl⟩
    change p.2.degree ≤ k at hp
    rw [slice_basis, ite_eq_right (by omega)]

def extract : AssociatedGraded (F σ) →ₗ[ℂ] Poly σ :=
  DirectSum.toModule ℂ ℕ (Poly σ) fun k =>
    ((prev (F σ) k).comap (F σ k).subtype).liftQ
      ((slice k).comp (F σ k).subtype) (fun _ h => slice_lower k h)

theorem extract_symbol (k : ℕ) (w : F σ k) :
    extract (symbol (F σ) k w) = slice k w.val := by
  rw [symbol_def, LinearMap.comp_apply, extract, DirectSum.toModule_lof]
  rfl

theorem left_inverse : Function.LeftInverse (extract (σ := σ)) assemble := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial a r =>
    rw [assemble_monomial, map_smul, term, extract_symbol, slice_basis]
    simp [← map_smul]

theorem assemble_slice (k : ℕ) (w : WeylAlgebra ℂ σ) (hw : w ∈ F σ k) :
    assemble (slice k w) = symbol (F σ) k ⟨w, hw⟩ := by
  induction hw using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add x y hx hy ix iy =>
    rw [map_add, map_add, ix, iy, ← map_add]
    rfl
  | smul r x hx ih =>
    rw [map_smul, map_smul, ih, ← map_smul]
    rfl
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    change p.2.degree ≤ k at hp
    rw [slice_basis]
    rcases hp.eq_or_lt with e | lt
    · subst k
      simp only [ite_true, assemble_monomial, AddEquiv.apply_symm_apply]
      exact one_smul ℂ (term p)
    · rw [ite_eq_right lt.ne, map_zero, eq_comm, symbol_eq_zero_iff]
      cases k with
      | zero => omega
      | succ k => rw [prev_succ]; exact basis_mem _ _ (Nat.le_of_lt_succ lt)

theorem right_inverse : Function.RightInverse (extract (σ := σ)) assemble := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add _ _ x y => rw [map_add, map_add, x, y]
  | of k a =>
    obtain ⟨w, rfl⟩ := principalSymbol_surjective (F σ) k a
    change assemble (extract (symbol (F σ) k w)) = symbol (F σ) k w
    rw [extract_symbol, assemble_slice k w.val w.property]

def grEquiv : AssociatedGraded (F σ) ≃ₐ[ℂ] Poly σ :=
  (AlgEquiv.ofBijective assemble ⟨left_inverse.injective, right_inverse.surjective⟩).symm

theorem gr_symbol (k : ℕ) (w : F σ k) :
    grEquiv (symbol (F σ) k w) = slice k w.val :=
  (AlgEquiv.symm_apply_eq _).mpr (assemble_slice k w.val w.property).symm

theorem slice_zero_iff (k : ℕ) (w : F σ k) :
    slice k w.val = 0 ↔ w.val ∈ prev (F σ) k := by
  rw [← gr_symbol, EmbeddingLike.map_eq_zero_iff, symbol_eq_zero_iff]

theorem slice_mul {k l : ℕ} (u : F σ k) (v : F σ l) :
    slice (k+l) (u.val * v.val) = slice k u.val * slice l v.val := by
  rw [← gr_symbol k u, ← gr_symbol l v, ← map_mul, symbol_mul_symbol, gr_symbol]

theorem slice_promote (k : ℕ) (w : F σ k) : slice (k+1) w.val = 0 :=
  slice_lower _ (by rw [prev_succ]; exact w.property)

theorem split_false (a : Bool × σ →₀ ℕ) (i : σ) : (splitExp a).1 i = a (false,i) :=
  Finsupp.equivMapDomain_apply (Equiv.boolProdEquivSum σ) a (.inl i)

theorem split_true (a : Bool × σ →₀ ℕ) (i : σ) : (splitExp a).2 i = a (true,i) :=
  Finsupp.equivMapDomain_apply (Equiv.boolProdEquivSum σ) a (.inr i)

theorem slice_X (i : σ) : slice 0 (X ℂ i) = MvPolynomial.X (false,i) := by
  classical
  have h : splitExp (Finsupp.single (false,i) 1) = (Finsupp.single i 1, 0) := by
    ext j <;> simp [split_false, split_true, Finsupp.single_apply]
  rw [show X ℂ i = B (Finsupp.single i 1, 0) by simp, slice_basis, ← h]
  simp [h, MvPolynomial.X]
  rw [← h, AddEquiv.symm_apply_apply]

theorem slice_D (i : σ) : slice 1 (D ℂ i) = MvPolynomial.X (true,i) := by
  classical
  have h : splitExp (Finsupp.single (true,i) 1) = (0, Finsupp.single i 1) := by
    ext j <;> simp [split_false, split_true, Finsupp.single_apply]
  rw [show D ℂ i = B (0, Finsupp.single i 1) by simp, slice_basis, ← h]
  simp [h, MvPolynomial.X]
  rw [← h, AddEquiv.symm_apply_apply]

/-- Homogeneity counts only the variables tagged true. -/
def homogeneous (σ : Type) (k : ℕ) : Submodule ℂ (Poly σ) :=
  Submodule.span ℂ ((fun a => MvPolynomial.monomial a (1 : ℂ)) ''
    {a : Bool × σ →₀ ℕ | (splitExp a).2.degree = k})

theorem slice_range (k : ℕ) :
    LinearMap.range ((slice k).comp (F σ k).subtype) = homogeneous σ k := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨w, hw⟩, rfl⟩
    change slice k w ∈ homogeneous σ k
    unfold F at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ x y => by rw [map_add]; exact add_mem x y)
      (fun r _ _ x => by rw [map_smul]; exact Submodule.smul_mem _ r x) hw
    rintro _ ⟨p, _, rfl⟩
    rw [slice_basis]
    split
    · rename_i h
      exact Submodule.subset_span ⟨splitExp.symm p, by simp [h], rfl⟩
    · exact zero_mem _
  · rintro _ ⟨a, ha, rfl⟩
    change (splitExp a).2.degree = k at ha
    refine ⟨⟨B (splitExp a), basis_mem _ _ ha.le⟩, ?_⟩
    change slice k (B (splitExp a)) = _
    rw [slice_basis, ite_eq_left ha, AddEquiv.symm_apply_apply]

theorem slice_add (k : ℕ) (u v : WeylAlgebra ℂ σ) :
    slice k (u + v) = slice k u + slice k v := map_add _ _ _

theorem gr_X (i : σ) :
    grEquiv (symbol (F σ) 0 ⟨X ℂ i, by
      simpa using XMonomial_mem (Finsupp.single i 1)⟩) = MvPolynomial.X (false,i) := by
  rw [gr_symbol]
  exact slice_X i

theorem gr_D (i : σ) :
    grEquiv (symbol (F σ) 1 ⟨D ℂ i, D_mem i⟩) = MvPolynomial.X (true,i) := by
  rw [gr_symbol]
  exact slice_D i

end HGM.T5.DifferentialPBW
