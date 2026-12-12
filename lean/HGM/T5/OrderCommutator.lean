module

public import HGM.T5.Submodule

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
namespace HGM.T5.Inheritance
open Integration Symbols GA
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
variable {R Z : Type} [Ring R] {S : Presentation R Z}

theorem Presentation.minus (S : Presentation R Z) {a : R} {d} (ha : S.atMost d a) :
    S.atMost d (-a) := by
  rcases ha with rfl|⟨k,hk,p,h⟩
  · exact .inl neg_zero
  · exact .inr ⟨k,hk,_,S.neg h⟩

inductive Built (S : Presentation R Z) (A : ℤ → R → Prop) : ℤ → R → Prop
  | atom {d x} : S.atMost d x → A d x → Built S A d x
  | up {d e x} : Built S A d x → d ≤ e → Built S A e x
  | add {d x y} : Built S A d x → Built S A d y → Built S A d (x+y)
  | mul {d e x y} : Built S A d x → Built S A e y → Built S A (d+e) (x*y)

variable {A : ℤ → R → Prop} {d e : ℤ} {x y : R}
theorem Built.bound (h : Built S A d x) : S.atMost d x := by
  induction h with
  | atom h _ => exact h
  | up _ h ih => exact S.mono ih h
  | add _ _ h g => exact S.sum h g
  | mul _ _ h g => exact S.prod h g

def Br (S : Presentation R Z) (d : ℤ) (x : R) (e : ℤ) (y : R) :=
  S.atMost (d+e-1) (x*y-y*x)

theorem Br.flip (h : Br S d x e y) : Br S e y d x := by
  unfold Br at *
  rw [add_comm e,← neg_sub (x*y) (y*x)]
  exact S.minus h

theorem Built.against (h : Built S A d x)
    (f : ∀ i a, A i a → Br S i a e y) : Br S d x e y := by
  induction h with
  | atom _ ha => exact f _ _ ha
  | up _ h ih => exact S.mono ih (by omega)
  | add _ _ h g =>
    unfold Br
    rw [add_mul,mul_add,add_sub_add_comm]
    exact S.sum h g
  | @mul i j a b ha hb h g =>
    unfold Br
    rw [show a*b*y-y*(a*b) = a*(b*y-y*b)+(a*y-y*a)*b by
      rw [mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]; abel]
    exact S.sum (S.mono (S.prod ha.bound g) (by omega)) (S.mono (S.prod h hb.bound) (by omega))

theorem fromAtoms (gen : ∀ i a p, S.sym i a p → Built S A i a)
    (comm : ∀ i a j b, A i a → A j b → Br S i a j b) : S.AlmostCommutative := by
  intro d e x y hx hy
  rcases hx with rfl|⟨i,hi,p,hp⟩
  · exact .inl (by simp)
  rcases hy with rfl|⟨j,hj,q,hq⟩
  · exact .inl (by simp)
  apply ((gen _ _ _ hp).up hi).against
  intro k a ha
  exact (((gen _ _ _ hq).up hj).against (fun l b hb => comm l b k a hb ha)).flip

section Operators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev EndD (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Module.End ℂ (T5.Dist E)
variable {D : Subalgebra ℂ (EndD E)}
local instance opRing (D : Subalgebra ℂ (EndD E)) : Ring D :=
  @Subalgebra.toRing ℂ (EndD E) _ _ _ D

inductive Letter (D : Subalgebra ℂ (EndD E)) : ℤ → D → Prop
  | scalar {a : D} (c : ℂ) : a.val = algebraMap ℂ (EndD E) c → Letter D 0 a
  | coord {a : D} (l : E →L[ℝ] ℝ) : a.val = T5.coord l → Letter D 0 a
  | deriv {a : D} (v : E) : a.val = weak v → Letter D 1 a

variable {F : Presentation D Z}
def Scalars (F : Presentation D Z) :=
  ∀ c : ℂ, ∃ a : D, a.val = algebraMap ℂ (EndD E) c ∧ F.atMost 0 a

theorem letters (sc : Scalars F) (i) (a : D) (j) (b : D)
    (ha : Letter D i a) (hb : Letter D j b) : Br F i a j b := by
  have central {u : D} {c : ℂ} (h : u.val = algebraMap ℂ (EndD E) c) (v : D) :
      u*v = v*u := Subtype.ext (by
        change u.val*v.val = v.val*u.val
        rw [h]; exact Algebra.commutes _ _)
  have cross {u v : D} {l : E →L[ℝ] ℝ} {w : E} (hu : u.val = weak w)
      (hv : v.val = T5.coord l) : Br F 1 u 0 v := by
    obtain ⟨z,hz,h⟩ := sc (l w)
    have eq : u*v-v*u = z := by
      apply Subtype.ext
      apply LinearMap.ext
      intro T
      change u.val (v.val T) - v.val (u.val T) = z.val T
      rw [hu,hv,hz,Algebra.algebraMap_eq_smul_one]
      exact weyl w l T
    unfold Br
    rw [eq]; exact h
  cases ha with
  | scalar c h => exact .inl (sub_eq_zero.mpr (central h b))
  | coord l h =>
    cases hb with
    | scalar c g => exact .inl (sub_eq_zero.mpr (central g a).symm)
    | deriv w g => exact (cross g h).flip
    | coord m g =>
      apply Or.inl
      apply sub_eq_zero.mpr
      apply Subtype.ext
      change a.val*b.val = b.val*a.val
      rw [h,g]
      exact LinearMap.ext (mult_comm _ _)
  | deriv w h =>
    cases hb with
    | scalar c g => exact .inl (sub_eq_zero.mpr (central g a).symm)
    | coord l g => exact cross h g
    | deriv u g =>
      apply Or.inl
      apply sub_eq_zero.mpr
      apply Subtype.ext
      change a.val*b.val = b.val*a.val
      rw [h,g]
      exact LinearMap.ext (weak_comm _ _)
end Operators

local instance : Ring D2 := @Subalgebra.toRing ℂ PlaneOp _ _ _ D2
local instance {n : ℕ} (B C : Form n) : Ring (Weyl B C) := @Subalgebra.toRing ℂ (Op n) _ _ _ (Weyl B C)
private theorem planeScalar (c : ℂ) :
    (Word.const c).op.val = algebraMap ℂ PlaneOp c := (Algebra.algebraMap_eq_smul_one c).symm

theorem planeAC : plane.AlmostCommutative := by
  refine fromAtoms (A := Letter D2) ?_ (letters (F := plane) (fun c =>
    ⟨_,planeScalar c,.inr ⟨0,le_rfl,_,.const c,rfl,.const c⟩⟩))
  rintro i _ p ⟨w,rfl,h⟩
  induction h with
  | const c => exact .atom (.inr ⟨0,le_rfl,_,_,rfl,.const c⟩) (.scalar c (planeScalar c))
  | x => exact .atom (.inr ⟨0,le_rfl,_,_,rfl,.x⟩) (.coord (ContinuousLinearMap.fst ℝ ℝ ℝ) rfl)
  | y => exact .atom (.inr ⟨0,le_rfl,_,_,rfl,.y⟩) (.coord (ContinuousLinearMap.snd ℝ ℝ ℝ) rfl)
  | dx => exact .atom (.inr ⟨1,le_rfl,_,_,rfl,.dx⟩) (.deriv Weights.ex rfl)
  | dy => exact .atom (.inr ⟨1,le_rfl,_,_,rfl,.dy⟩) (.deriv Weights.ey rfl)
  | promote _ ih => exact ih.up (by omega)
  | add _ _ h g => exact h.add g
  | mul _ _ h g => rw [Nat.cast_add]; exact h.mul g

variable {n : ℕ} {B C : Form n}
private def pack {d : ℕ} {x p} (h : Order B C d x p) : Weyl B C := ⟨x,d,p,h⟩
private abbrev Made (B C : Form n) := Built (ambient B C) (Letter (Weyl B C))

private theorem basic {d : ℕ} {x p} (h : Order B C d x p)
    (a : Letter (Weyl B C) d (pack h)) : Made B C d (pack h) :=
  .atom (.inr ⟨_,le_rfl,_,h⟩) a

private theorem madeSlack (l : P →L[ℝ] ℝ) (R : Form n)
    (hl : ∀ w, l (forms B C w) = ⟪w,R w⟫) {p}
    (hs : Order B C 0 (mult (slack_smooth (forms_smooth B C) l)) p) :
    Made B C 0 (pack hs) := by
  let L := (1/2:ℝ) • R
  let w := fun i => pack (Order.w (B := B) (C := C) i)
  let g := fun i => pack (Order.grad (B := B) (C := C) L i)
  let u := ∑ i, w i * g i
  have hu : Made B C 0 u := by
    have zero : Made B C 0 0 := .atom (.inl rfl) (.scalar 0 (map_zero _).symm)
    refine Finset.sum_induction _ (fun z => Made B C 0 z) (fun _ _ => Built.add) zero ?_
    intro i _
    exact (basic (.w i) (.coord (score (e i)) rfl)).mul
      (basic (.grad L i) (.coord (lift (gradForm L (e i))) rfl))
  have hc : Made B C 0 (pack hs + u) := by
    apply Built.atom ((ambient B C).sum (a := pack hs) (.inr ⟨0,le_rfl,p,hs⟩) hu.bound)
    apply Letter.coord (l.comp (fstL n))
    rw [coord_split l R hl]
    change _ + (∑ i, w i * g i : Weyl B C).val = _
    rw [show (∑ i, w i * g i : Weyl B C).val =
      ∑ i, (w i * g i).val from map_sum (Weyl B C).val _ _]
    rfl
  have hneg : Made B C 0 (-u) := by
    have h := (basic (Order.scalar (B := B) (C := C) (-1)) (.scalar _ rfl)).mul hu
    have eq : pack (Order.scalar (B := B) (C := C) (-1))*u = -u := by
      apply Subtype.ext
      change algebraMap ℂ (Op n) (-1) * u.val = -u.val
      rw [Algebra.algebraMap_eq_smul_one]
      apply LinearMap.ext
      intro x
      apply pair_ext
      intro φ
      change (-1:ℂ) * pair (u.val x) φ = -pair (u.val x) φ
      ring
    rw [eq] at h
    exact h
  simpa only [add_neg_cancel_right] using hc.add hneg

theorem ambientAC (B C : Form n) : (ambient B C).AlmostCommutative := by
  refine fromAtoms (A := Letter (Weyl B C)) ?_ (letters (F := ambient B C) (fun c =>
    ⟨pack (.scalar c),rfl,.inr ⟨0,le_rfl,_,Order.scalar c⟩⟩))
  suffices h : ∀ {i x p} (h : Order B C i x p), Made B C i (pack h) from
    fun _ _ _ hx => h hx
  intro i x p h
  induction h with
  | scalar c => exact basic (.scalar c) (.scalar c rfl)
  | x => exact madeSlack _ B (fun _ => rfl) .x
  | y => exact madeSlack _ C (fun _ => rfl) .y
  | w i => exact basic (.w i) (.coord (score (e i)) rfl)
  | grad R i => exact basic (.grad R i) (.coord (lift (gradForm R (e i))) rfl)
  | x' => exact basic .x' (.deriv (Weights.ex,0) rfl)
  | y' => exact basic .y' (.deriv (Weights.ey,0) rfl)
  | w' i => exact basic (.w' i) (.deriv (0,e i) rfl)
  | up _ ih => exact ih.up (by omega)
  | add _ _ h g => exact h.add g
  | mul _ _ h g => rw [Nat.cast_add]; exact h.mul g

theorem ambientClosed (B C : Form n) (basis : (ambient B C).FiniteBasis) :
    SubClosed B C := subClosed B C (ambientAC B C) basis

theorem planeClosedOfBasis (basis : plane.FiniteBasis) : PlaneClosed :=
  planeClosed planeAC basis

open HGM.Normal in
theorem theorem5_one_of_basis {k : ℕ} (s : Spectrum k)
    (b : OrthonormalBasis (Index s) ℝ (Space s))
    (alg : Oaku (ident (N s)) (diag s))
    (totalBasis : (ambient (ident (N s)) (diag s)).FiniteBasis)
    (planeBasis : plane.FiniteBasis) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) :=
  theorem5_one s b alg (ambientClosed _ _ totalBasis) (planeClosedOfBasis planeBasis)

end HGM.T5.Inheritance
