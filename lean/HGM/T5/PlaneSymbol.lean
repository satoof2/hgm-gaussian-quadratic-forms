module

public import HGM.T5.OrderComparison
public import HGM.T5.DifferentialSymbol

@[expose] public section
noncomputable section
namespace HGM.T5
open WeylAlgebra DifferentialPBW Algebra.Filtration

/-- Induction by filtered expressions, valid also for the total space. -/
theorem DifferentialPBW.filtered_induction {σ : Type}
    (P : ℕ → WeylAlgebra ℂ σ → Prop)
    (scalar : ∀ c, P 0 (algebraMap ℂ _ c))
    (x : ∀ i, P 0 (X ℂ i)) (d : ∀ i, P 1 (WeylAlgebra.D ℂ i))
    (promote : ∀ {k u}, P k u → P (k+1) u)
    (add : ∀ {k u v}, P k u → P k v → P k (u+v))
    (mul : ∀ {k l u v}, P k u → P l v → P (k+l) (u*v))
    {k : ℕ} {u : WeylAlgebra ℂ σ} (hu : u ∈ F σ k) : P k u := by
  have liftP {i j w} (h : i ≤ j) (a : P i w) : P j w := by
    induction h with
    | refl => exact a
    | step _ ih => exact promote ih
  have one : P 0 1 := by simpa using scalar 1
  have px (α : σ →₀ ℕ) : P 0 (XMonomial ℂ α) := by
    induction α using Finsupp.induction with
    | zero => simpa using one
    | single_add i n α _ hn ih =>
      rw [XMonomial_add, XMonomial_single]
      apply mul (k := 0) (l := 0) _ ih
      clear hn
      induction n with
      | zero => simpa using one
      | succ n h => rw [pow_succ]; exact mul h (x i)
  have pd (β : σ →₀ ℕ) : P β.degree (DMonomial ℂ β) := by
    induction β using Finsupp.induction with
    | zero => simpa using one
    | single_add i n β _ hn ih =>
      rw [DMonomial_add, DMonomial_single, map_add, Finsupp.degree_single]
      apply mul _ ih
      clear hn
      induction n with
      | zero => simpa using one
      | succ n h => rw [pow_succ]; exact mul h (d i)
  unfold F at hu
  refine Submodule.span_induction ?_ (liftP (Nat.zero_le k) (by simpa using scalar 0))
    (fun _ _ _ _ a b => add a b) (fun r w _ h => ?_) hu
  · rintro _ ⟨⟨α,β⟩, h, rfl⟩
    rw [universalPbwBasis_apply]
    exact liftP (by simpa using (show β.degree ≤ k from h)) (mul (px α) (pd β))
  · simpa [Algebra.smul_def] using mul (scalar r) h

namespace PlaneSymbol
open Symbols Integration OrderComparison

abbrev A := WeylAlgebra ℂ Bool

def index : Bool ≃ IntegrationGrowth.Idx 0 where
  toFun := Sum.inl
  invFun := Sum.elim id Fin.elim0
  left_inv _ := rfl
  right_inv := by rintro (i|i); rfl; exact Fin.elim0 i

def eval (z : Phase 0) : Poly Bool →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun i =>
    let w := if i.1 then z.2 else z.1
    if i.2 then w.1.2 else w.1.1

def Represents (k : ℕ) (u : A) := ∃ a p, read a = u ∧ Grade k a p

theorem represent {k : ℕ} {u : A} (hu : u ∈ F Bool k) : Represents k u := by
  refine filtered_induction Represents (fun c => ⟨.const c, _, rfl, .const c⟩) ?_ ?_ ?_ ?_ ?_ hu
  · rintro (_|_)
    · exact ⟨.x, _, rfl, .x⟩
    · exact ⟨.y, _, rfl, .y⟩
  · rintro (_|_)
    · exact ⟨.dx, _, rfl, .dx⟩
    · exact ⟨.dy, _, rfl, .dy⟩
  · rintro k _ ⟨a,p,rfl,h⟩
    exact ⟨a, _, rfl, h.promote⟩
  · rintro k _ _ ⟨a,p,rfl,h⟩ ⟨b,q,rfl,g⟩
    exact ⟨.add a b, _, rfl, h.add g⟩
  · rintro k l _ _ ⟨a,p,rfl,h⟩ ⟨b,q,rfl,g⟩
    exact ⟨.mul a b, _, rfl, h.mul g⟩

theorem grade_symbol {k : ℕ} {a : Word} {p : Sym 0} (h : Grade k a p) :
    read a ∈ F Bool k ∧ ∀ z, p z = eval z (slice k (read a)) := by
  induction h with
  | const c =>
    rw [OrderComparison.read]
    have hc := algebraMap_mem_zero (F Bool) c
    refine ⟨hc, fun z => ?_⟩
    rw [← gr_symbol 0 ⟨_,hc⟩, symbol_algebraMap, AlgEquiv.commutes, AlgHom.commutes]
    rfl
  | x | y =>
    rw [OrderComparison.read]
    constructor
    · first | simpa using XMonomial_mem (Finsupp.single false 1)
            | simpa using XMonomial_mem (Finsupp.single true 1)
    · intro z
      rw [slice_X, eval, MvPolynomial.aeval_X]
      rfl
  | dx | dy =>
    rw [OrderComparison.read]
    refine ⟨D_mem _, fun z => ?_⟩
    rw [slice_D, eval, MvPolynomial.aeval_X]
    rfl
  | promote _ ih =>
    refine ⟨monotone_F (Nat.le_succ _) ih.1, fun z => ?_⟩
    rw [slice_promote _ ⟨_,ih.1⟩, map_zero]
    rfl
  | add _ _ ih jh =>
    rw [OrderComparison.read]
    refine ⟨add_mem ih.1 jh.1, fun z => ?_⟩
    rw [Pi.add_apply, ih.2, jh.2, map_add, map_add]
  | mul _ _ ih jh =>
    rw [OrderComparison.read]
    refine ⟨(product_bounds ih.1 jh.1).1, fun z => ?_⟩
    rw [Pi.mul_apply, ih.2, jh.2, slice_mul ⟨_,ih.1⟩ ⟨_,jh.1⟩, map_mul]

theorem mem_iff_grade (k : ℕ) (u : A) :
    u ∈ F Bool k ↔ ∃ a : Word, ∃ p, a.op = planeEquiv u ∧ Grade k a p := by
  constructor
  · intro h
    obtain ⟨a,p,rfl,g⟩ := represent h
    exact ⟨a,p,Subtype.ext (read_act a).symm,g⟩
  · rintro ⟨a,p,e,g⟩
    rw [← read_eq e]
    exact (grade_symbol g).1

theorem grade_gr {k : ℕ} {a : Word} {p : Sym 0} {u : F Bool k}
    (e : a.op = planeEquiv u.val) (h : Grade k a p) (z : Phase 0) :
    p z = eval z (grEquiv (symbol (F Bool) k u)) := by
  rw [gr_symbol, (grade_symbol h).2, read_eq e]

theorem unique {k : ℕ} {a b : Word} {p q : Sym 0}
    (e : a.act = b.act) (ha : Grade k a p) (hb : Grade k b q) : p = q := by
  have he : read a = read b := WeylAction.plane_faithful (by rw [read_act, read_act, e])
  funext z
  rw [(grade_symbol ha).2, (grade_symbol hb).2, he]

end PlaneSymbol
end HGM.T5
