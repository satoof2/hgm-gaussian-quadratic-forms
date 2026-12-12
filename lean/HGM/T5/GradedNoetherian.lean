module

public import HGM.T5.GradedBasis
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
set_option maxHeartbeats 1000000


/-! Finite generation of the order graded rings for both operator presentations. -/
noncomputable section
namespace HGM.T5.Inheritance
open Polynomial
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

namespace Presentation
variable {R Z : Type} [Ring R] (S : Presentation R Z)

@[instance_reducible] def commGr (ac : S.AlmostCommutative) : CommRing S.Gr where
  toRing := inferInstance
  mul_comm := by
    intro x y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul,← map_mul,Ideal.Quotient.eq]
    intro n
    change S.atMost _ ((p.val*q.val-q.val*p.val).coeff n)
    rw [coeff_sub,coeff_mul,← Finset.Nat.sum_antidiagonal_swap,coeff_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (S.atMost _) (fun _ _ => S.sum) (.inl rfl) ?_
    intro ij hij
    have := Finset.mem_antidiagonal.mp hij
    exact S.mono (ac (p.property ij.2) (q.property ij.1)) (by omega)

def classOf {d x p} (h : S.sym d x p) : S.rees :=
  S.homogeneous d x (.inr ⟨d,le_rfl,_,h⟩)

theorem noetherianOfGenerators (ac : S.AlmostCommutative)
    (ι : Type) [Finite ι] (v : ι → S.rees) (c : ℂ →+* R)
    (hc : ∀ z, S.atMost 0 (c z))
    (gen : ∀ A : Subring R[X], (∀ i, (v i).val ∈ A) →
      (∀ z, C (c z) ∈ A) → X ∈ A →
      ∀ d x p, S.sym d x p → monomial d x ∈ A) : IsNoetherianRing S.Gr := by
  classical
  let := S.commGr ac
  let sc : ℂ →+* S.rees := (C.comp c).codRestrict S.rees (fun z => by
    intro n
    change S.atMost _ ((C (c z)).coeff n)
    rw [coeff_C]
    split
    · exact S.mono (hc z) (by omega)
    · exact .inl rfl)
  let π := Ideal.Quotient.mk S.lower
  let f := MvPolynomial.eval₂Hom (π.comp sc) (fun i => π (v i))
  apply isNoetherianRing_of_surjective (MvPolynomial ι ℂ) S.Gr f
  let A := (f.range.comap π).map S.rees.subtype
  have hv (i) : (v i).val ∈ A := ⟨v i,⟨MvPolynomial.X i,
    MvPolynomial.eval₂Hom_X' _ _ _⟩,rfl⟩
  have hs (z) : C (c z) ∈ A := ⟨sc z,⟨MvPolynomial.C z,
    MvPolynomial.eval₂Hom_C _ _ _⟩,rfl⟩
  have hx : (X : R[X]) ∈ A := by
    have ho : S.atMost 0 1 := .inr ⟨0,le_rfl,_,S.one⟩
    let u := S.homogeneous 1 1 (S.mono ho (by norm_num))
    have hu : u.val = X := monomial_one_one_eq_X
    have hl : u ∈ S.lower := by
      intro n
      rw [hu,coeff_X]
      split
      · exact S.mono ho (by omega)
      · exact .inl rfl
    exact ⟨u,⟨0,(map_zero f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hl).symm⟩,hu⟩
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr : r.val ∈ A := by
    rw [r.val.as_sum_support]
    apply A.sum_mem
    intro n _
    rcases r.property n with he|⟨d,hd,p,hp⟩
    · rw [he,map_zero]; exact A.zero_mem
    obtain ⟨q,hq⟩ := S.raise hp (show d ≤ n by omega)
    exact gen A hv hs hx n _ _ hq
  obtain ⟨u,hu,he⟩ := hr
  have eq : u = r := Subtype.ext he
  subst u
  exact hu
end Presentation

open Integration Symbols GA
open scoped RealInnerProductSpace
local instance : Ring D2 := @Subalgebra.toRing ℂ PlaneOp _ _ _ D2
local instance {n : ℕ} (B C : Form n) : Ring (Weyl B C) :=
  @Subalgebra.toRing ℂ (Op n) _ _ _ (Weyl B C)

private def pg {w d p} (h : Grade d w p) : plane.rees :=
  plane.classOf (x := w.op) (d := d) (p := p) ⟨w,rfl,h⟩

theorem planeNoetherian : IsNoetherianRing plane.Gr := by
  let v : Fin 4 → plane.rees := ![pg .x,pg .y,pg .dx,pg .dy]
  have sc (c : ℂ) : (Word.const c).op = algebraMap ℂ D2 c :=
    Subtype.ext (Algebra.algebraMap_eq_smul_one c).symm
  refine plane.noetherianOfGenerators planeAC (Fin 4) v (algebraMap ℂ D2)
    (fun c => .inr ⟨0,le_rfl,_,_,sc c,.const c⟩) ?_
  rintro A hv hs hx d _ p ⟨w,rfl,h⟩
  induction h with
  | const c => rw [sc]; exact hs c
  | x => exact hv 0
  | y => exact hv 1
  | dx => exact hv 2
  | dy => exact hv 3
  | promote _ ih => rw [← monomial_mul_X]; exact A.mul_mem ih hx
  | @add d a b _ _ _ _ ha hb =>
    change monomial d (a.op+b.op) ∈ A
    rw [map_add]; exact A.add_mem ha hb
  | @mul d e a b _ _ _ _ ha hb =>
    change monomial (d+e) (a.op*b.op) ∈ A
    rw [← monomial_mul_monomial]; exact A.mul_mem ha hb

variable {n : ℕ} {B C : Form n}
private def opOf {d x p} (h : Order B C d x p) : Weyl B C := ⟨x,d,p,h⟩
private def ag {d x p} (h : Order B C d x p) : (ambient B C).rees :=
  (ambient B C).classOf (x := opOf h) (d := d) (p := p) h

/-- Although Order.grad allows arbitrary forms, these letters belong to the
linear span of the finitely many integration coordinates. -/
private theorem linearSlope (R : Form n) (i : Fin n) :
    opOf (Order.grad (B := B) (C := C) R i) =
      ∑ j, algebraMap ℂ (Weyl B C) (gradForm R (e i) (e j)) * opOf (Order.w j) := by
  let l := gradForm R (e i)
  have hl (w : E n) : l w = ∑ j, (l (e j)) * score (e j) ((0:P),w) := by
    conv_lhs => rw [← expand w]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change l (w j • e j) = l (e j) * ⟪e j,w⟫
    rw [map_smul,smul_eq_mul,mul_comm]
    simp [e,EuclideanSpace.inner_single_left]
  apply Subtype.ext
  let g := fun j => algebraMap ℂ (Weyl B C) (l (e j)) * opOf (Order.w j)
  change coord (lift l) = (Weyl B C).val (∑ j, g j)
  rw [map_sum]
  change coord (lift l) = ∑ j, algebraMap ℂ (Op n) (l (e j)) * wop j
  apply LinearMap.ext
  intro U
  apply pair_ext
  intro φ
  let ev : Op n →ₗ[ℂ] ℂ :=
    { toFun := fun a => pair (a U) φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (coord (lift l)) = ev _
  rw [map_sum]
  let m (a : Total n →L[ℝ] ℝ) := M (Complex.ofRealCLM.comp a).contDiff φ
  simp_rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul]
  change U.val (m (lift l)) = ∑ j, (l (e j) : ℂ) • U.val (m (score (e j)))
  simp_rw [← map_smul,← map_sum]
  congr 1
  apply Subtype.ext
  funext z
  have h := congrArg Complex.ofReal (hl z.2)
  rw [Complex.ofReal_sum] at h
  simp only [Complex.ofReal_mul] at h
  rw [Submodule.coe_sum,Finset.sum_apply]
  change (l z.2 : ℂ) * φ.val z =
    ∑ j, (l (e j) : ℂ) * ((score (e j) z : ℂ) * φ.val z)
  simp_rw [← mul_assoc,← Finset.sum_mul]
  exact congrArg (· * φ.val z) h

theorem ambientNoetherian (B C : Form n) : IsNoetherianRing (ambient B C).Gr := by
  let v : Fin 4 ⊕ Fin n ⊕ Fin n → (ambient B C).rees :=
    Sum.elim ![ag .x,ag .y,ag .x',ag .y'] (Sum.elim (fun i => ag (.w i)) (fun i => ag (.w' i)))
  refine (ambient B C).noetherianOfGenerators (ambientAC B C) _ v (algebraMap ℂ (Weyl B C))
    (fun c => .inr ⟨0,le_rfl,_,Order.scalar c⟩) ?_
  intro A hv hs hx
  suffices g : ∀ {d x p} (h : Order B C d x p), monomial d (opOf h) ∈ A from
    fun _ _ _ h => g h
  intro d x p h
  induction h with
  | scalar z => exact hs z
  | x => exact hv (.inl 0)
  | y => exact hv (.inl 1)
  | x' => exact hv (.inl 2)
  | y' => exact hv (.inl 3)
  | w i => exact hv (.inr (.inl i))
  | w' i => exact hv (.inr (.inr i))
  | grad R i =>
    rw [linearSlope,map_sum]
    apply A.sum_mem
    intro j _
    rw [monomial_zero_left,map_mul]
    exact A.mul_mem (hs (gradForm R (e i) (e j))) (hv (.inr (.inl j)))
  | @up d _ _ h ih =>
    change monomial (d+1) (opOf h) ∈ A
    rw [← monomial_mul_X]; exact A.mul_mem ih hx
  | @add d _ _ _ _ h g ha hb =>
    change monomial d (opOf h+opOf g) ∈ A
    rw [map_add]; exact A.add_mem ha hb
  | @mul d e _ _ _ _ h g ha hb =>
    change monomial (d+e) (opOf h*opOf g) ∈ A
    rw [← monomial_mul_monomial]; exact A.mul_mem ha hb

theorem planeBasis : plane.FiniteBasis := by
  let := planeNoetherian
  exact plane.finiteBasisOfGr

theorem ambientBasis (B C : Form n) : (ambient B C).FiniteBasis := by
  let := ambientNoetherian B C
  exact (ambient B C).finiteBasisOfGr

theorem total_inheritance (B C : Form n) : SubClosed B C :=
  ambientClosed B C (ambientBasis B C)

theorem plane_inheritance : PlaneClosed := planeClosedOfBasis planeBasis

open HGM.Normal in
theorem theorem5_one_of_oaku {k : ℕ} (s : Spectrum k)
    (b : OrthonormalBasis (Index s) ℝ (Space s))
    (alg : Oaku (ident (N s)) (diag s)) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) :=
  theorem5_one s b alg (total_inheritance _ _) plane_inheritance

end HGM.T5.Inheritance
