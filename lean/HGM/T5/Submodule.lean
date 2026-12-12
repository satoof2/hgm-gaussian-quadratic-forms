module

public import HGM.T5.IntegrationIdeal

@[expose] public section
set_option maxHeartbeats 1000000


/-! Characteristic containment for cyclic submodules, with a common order
filtration for the ambient and plane operator algebras. -/
noncomputable section
namespace HGM.T5.Inheritance
open Integration Symbols
set_option maxHeartbeats 1200000
variable {R Z : Type} [Ring R]

/-- A principal symbol presentation. A given operator can have many expressions. -/
structure Presentation (R Z : Type) [Ring R] where
  sym : ℕ → R → (Z → ℂ) → Prop
  one : sym 0 1 1
  zero : sym 0 0 0
  neg : ∀ {d a p}, sym d a p → sym d (-a) (-p)
  add : ∀ {d a b p q}, sym d a p → sym d b q → sym d (a+b) (p+q)
  mul : ∀ {d e a b p q}, sym d a p → sym e b q → sym (d+e) (a*b) (p*q)
  up : ∀ {d a p}, sym d a p → sym (d+1) a 0
  exhaustive : ∀ a, ∃ d p, sym d a p

namespace Presentation
variable (S : Presentation R Z)

def charSet (K : Ideal R) : Set Z := {z | ∀ a ∈ K, ∀ d p, S.sym d a p → p z = 0}

/-- Negative steps contain only zero, including the step below order zero. -/
def atMost (d : ℤ) (a : R) := a = 0 ∨ ∃ k : ℕ, (k : ℤ) ≤ d ∧ ∃ p, S.sym k a p

theorem raise {k l : ℕ} {a : R} {p} (h : S.sym k a p) (hle : k ≤ l) :
    ∃ q, S.sym l a q := by
  induction hle with
  | refl => exact ⟨_,h⟩
  | step _ ih => obtain ⟨_,h'⟩ := ih; exact ⟨_,S.up h'⟩

theorem mono {d e : ℤ} {a} (h : S.atMost d a) (hle : d ≤ e) : S.atMost e a := by
  rcases h with h|⟨k,hk,hp⟩
  · exact .inl h
  · exact .inr ⟨k,hk.trans hle,hp⟩

theorem sum {d : ℤ} {a b} (ha : S.atMost d a) (hb : S.atMost d b) :
    S.atMost d (a+b) := by
  rcases ha with rfl|⟨k,hk,p,hp⟩
  · simpa using hb
  rcases hb with rfl|⟨l,hl,q,hq⟩
  · simpa using (show S.atMost d a from .inr ⟨k,hk,p,hp⟩)
  obtain ⟨_,ha⟩ := S.raise hp (le_max_left k l)
  obtain ⟨_,hb⟩ := S.raise hq (le_max_right k l)
  exact .inr ⟨max k l,by omega,_,S.add ha hb⟩

theorem prod {d e : ℤ} {a b} (ha : S.atMost d a) (hb : S.atMost e b) :
    S.atMost (d+e) (a*b) := by
  rcases ha with rfl|⟨k,hk,p,hp⟩
  · exact .inl (zero_mul _)
  rcases hb with rfl|⟨l,hl,q,hq⟩
  · exact .inl (mul_zero _)
  exact .inr ⟨k+l,by omega,_,S.mul hp hq⟩

theorem bounded (x : R) : ∃ d : ℕ, S.atMost d x := by
  obtain ⟨d,p,h⟩ := S.exhaustive x
  exact ⟨d,.inr ⟨d,le_rfl,p,h⟩⟩

/-- The associated graded algebra is commutative. -/
def AlmostCommutative := ∀ {d e : ℤ} {a b}, S.atMost d a → S.atMost e b →
  S.atMost (d+e-1) (a*b-b*a)

/-- A finite standard basis suffices. Only the weaker coefficient bound d
is needed here, even when a generator has positive order. -/
def FiniteBasis := ∀ L : Ideal R, ∃ T : Finset R, (∀ t ∈ T, t ∈ L) ∧
  ∀ (d : ℤ) (x : R), x ∈ L → S.atMost d x →
    ∃ f : R → R, (∀ t ∈ T, S.atMost d (f t)) ∧ x = ∑ t ∈ T, f t * t

def imageIdeal (K : Ideal R) (r : R) : Ideal R where
  carrier := {x | ∃ y, x-y*r ∈ K}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x z ⟨y,hy⟩ ⟨w,hw⟩
    exact ⟨y+w,by rw [add_mul,add_sub_add_comm]; exact K.add_mem hy hw⟩
  smul_mem' := by
    rintro a x ⟨y,hy⟩
    exact ⟨a*y,by rw [mul_assoc,smul_eq_mul,← mul_sub]; exact K.mul_mem_left a hy⟩

def Shift (K : Ideal R) (r : R) := ∃ c : ℕ, ∀ (d : ℤ) (x : R),
  x ∈ imageIdeal K r → S.atMost d x → ∃ y, x-y*r ∈ K ∧ S.atMost (d+c) y

theorem shift (basis : S.FiniteBasis) (K : Ideal R) (r : R) : S.Shift K r := by
  classical
  obtain ⟨T,ht,hT⟩ := basis (imageIdeal K r)
  have ex (t : R) : ∃ y, t ∈ T → t-y*r ∈ K := by
    by_cases h : t ∈ T
    · obtain ⟨y,hy⟩ := ht t h; exact ⟨y,fun _ => hy⟩
    · exact ⟨0,by simp [h]⟩
  choose y hy using ex
  choose c hc using fun t => S.bounded (y t)
  refine ⟨T.sup c,fun d x hx hd => ?_⟩
  obtain ⟨f,hf,rfl⟩ := hT d x hx hd
  refine ⟨∑ t ∈ T, f t * y t,?_,?_⟩
  · rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply K.sum_mem
    intro t h
    rw [mul_assoc,← mul_sub]
    exact K.mul_mem_left _ (hy t h)
  · exact Finset.sum_induction _ (fun z => S.atMost (d+↑(T.sup c)) z)
      (fun _ _ => S.sum) (.inl rfl) (fun t h =>
        S.prod (hf t h) (S.mono (hc t) (by exact_mod_cast Finset.le_sup h (f := c))))

theorem drop (ac : S.AlmostCommutative) {K : Ideal R} {a : R} (ha : a ∈ K)
    {d : ℕ} {p} (hp : S.sym d a p) (r : R) {e : ℤ} (hr : S.atMost e r) (m : ℕ) :
    ∃ b, a^m*r-b ∈ K ∧ S.atMost (e + m*((d:ℤ)-1)) b := by
  induction m with
  | zero => exact ⟨r,by simp,by simpa using hr⟩
  | succ m ih =>
    obtain ⟨b,hb,ho⟩ := ih
    refine ⟨a*b-b*a,?_,?_⟩
    · rw [pow_succ',mul_assoc,sub_sub_eq_add_sub,add_sub_right_comm,← mul_sub]
      exact K.add_mem (K.mul_mem_left a hb) (K.mul_mem_left b ha)
    · refine S.mono (ac (d := d) (.inr ⟨d,le_rfl,p,hp⟩) ho) ?_
      push_cast
      exact le_of_eq (by ring)

theorem power {a : R} {d p} (h : S.sym d a p) (m : ℕ) :
    S.sym (m*d) (a^m) (p^m) := by
  induction m with
  | zero => simpa using S.one
  | succ m ih => rw [Nat.succ_mul,pow_succ,pow_succ]; exact S.mul ih h

theorem containment (ac : S.AlmostCommutative) {K : Ideal R} {r : R}
    (lift : S.Shift K r) : S.charSet (colon K r) ⊆ S.charSet K := by
  intro z hz a ha d p hp
  obtain ⟨e,he⟩ := S.bounded r
  obtain ⟨c,hc⟩ := lift
  let m := e+c+1
  obtain ⟨b,hb,ho⟩ := S.drop ac ha hp r he m
  obtain ⟨y,hy,ord⟩ := hc _ b ⟨a^m,by simpa only [neg_sub] using K.neg_mem hb⟩ ho
  have lt : (e:ℤ) + m*((d:ℤ)-1) + c < ↑(m*d) := by
    push_cast
    rw [mul_sub,mul_one]
    have hm : (m:ℤ) = e+c+1 := by simp [m]
    omega
  have low : S.sym (m*d) y 0 := by
    rcases ord with rfl|⟨k,hk,q,hq⟩
    · obtain ⟨q,hq⟩ := S.raise S.zero (Nat.zero_le (m*d))
      cases hmd : m*d with
      | zero => exact S.zero
      | succ l => obtain ⟨_,hl⟩ := S.raise S.zero (Nat.zero_le l); exact S.up hl
    · obtain ⟨_,hu⟩ := S.raise hq (show k ≤ m*d-1 by omega)
      simpa only [Nat.sub_add_cancel (show 1 ≤ m*d by omega)] using S.up hu
  have hmem : a^m + -y ∈ colon K r := by
    change (a^m + -y)*r ∈ K
    rw [add_mul,neg_mul,← sub_eq_add_neg]
    simpa only [sub_add_sub_cancel] using K.add_mem hb hy
  have h := hz _ hmem _ _ (S.add (S.power hp m) (S.neg low))
  simpa [Pi.pow_apply,m] using h
end Presentation

variable {n : ℕ}
set_option synthInstance.maxHeartbeats 180000
local instance : Ring D2 := @Subalgebra.toRing ℂ PlaneOp _ _ _ D2
local instance (B C : Form n) : Ring (Weyl B C) := @Subalgebra.toRing ℂ (Op n) _ _ _ (Weyl B C)
def ambient (B C : Form n) : Presentation (Weyl B C) (Phase n) where
  sym d a p := Order B C d a.val p
  one := by simpa using! (Order.scalar (B := B) (C := C) 1)
  zero := by simpa using! (Order.scalar (B := B) (C := C) 0)
  neg := by
    intro d a p h
    change Order B C d (-a.val) (-p)
    have eq : (fun _ : Phase n => (-1:ℂ)) * p = -p := by ext; simp
    simpa only [eq,zero_add,map_neg,map_one,neg_mul,one_mul,neg_one_mul] using! (Order.scalar (-1)).mul h
  add := fun ha hb => ha.add hb
  mul := fun ha hb => ha.mul hb
  up := fun h => h.up
  exhaustive := fun a => a.property

private theorem graded (a : Word) : ∃ d p, Grade d a p := by
  induction a with
  | const c => exact ⟨_,_,.const c⟩
  | x => exact ⟨_,_,.x⟩
  | y => exact ⟨_,_,.y⟩
  | dx => exact ⟨_,_,.dx⟩
  | dy => exact ⟨_,_,.dy⟩
  | add a b ha hb =>
    have raise {k l : ℕ} {w p} (h : Grade k w p) (hle : k ≤ l) : ∃ q, Grade l w q := by
      induction hle with
      | refl => exact ⟨_,h⟩
      | step _ ih => obtain ⟨_,h'⟩ := ih; exact ⟨_,h'.promote⟩
    obtain ⟨k,_,ha⟩ := ha
    obtain ⟨l,_,hb⟩ := hb
    obtain ⟨_,ha⟩ := raise ha (le_max_left k l)
    obtain ⟨_,hb⟩ := raise hb (le_max_right k l)
    exact ⟨_,_,ha.add hb⟩
  | mul a b ha hb =>
    obtain ⟨_,_,ha⟩ := ha
    obtain ⟨_,_,hb⟩ := hb
    exact ⟨_,_,ha.mul hb⟩

def plane : Presentation D2 (Phase 0) where
  sym d a p := ∃ w : Word, w.op = a ∧ Grade d w p
  one := ⟨.const 1,Subtype.ext (by simp [Word.op,Word.act]),.const 1⟩
  zero := ⟨.const 0,Subtype.ext (by simp [Word.op,Word.act]),.const 0⟩
  neg := by
    rintro d _ p ⟨w,rfl,h⟩
    refine ⟨.mul (.const (-1)) w,Subtype.ext ?_,?_⟩
    · change ((-1:ℂ) • (1:PlaneOp)) * w.act = -w.act
      apply LinearMap.ext
      intro x
      change (-1:ℂ) • w.act x = -(w.act x)
      apply pair_ext
      intro φ
      change (-1:ℂ) * pair (w.act x) φ = -pair (w.act x) φ
      ring
    have eq : (fun _ : Phase 0 => (-1:ℂ)) * p = -p := by ext; simp
    simpa only [eq,zero_add] using (Grade.const (-1)).mul h
  add := by
    rintro d _ _ p q ⟨w,rfl,h⟩ ⟨v,rfl,g⟩
    exact ⟨.add w v,rfl,h.add g⟩
  mul := by
    rintro d e _ _ p q ⟨w,rfl,h⟩ ⟨v,rfl,g⟩
    exact ⟨.mul w v,rfl,h.mul g⟩
  up := by
    rintro d _ p ⟨w,rfl,h⟩
    exact ⟨w,rfl,h.promote⟩
  exhaustive := by
    intro a
    obtain ⟨w,hw⟩ := a.property
    obtain ⟨d,p,h⟩ := graded w
    exact ⟨d,p,w,Subtype.ext hw,h⟩

theorem plane_char (J : Ideal D2) : plane.charSet J = char2 J := by
  ext z
  constructor
  · intro h w hw k p hg
    exact h w.op hw k p ⟨w,rfl,hg⟩
  · rintro h _ ha k p ⟨w,rfl,hg⟩
    exact h w ha k p hg

theorem closed (S : Presentation R (Phase n)) (ac : S.AlmostCommutative)
    (basis : S.FiniteBasis) (K : Ideal R)
    (hk : ∀ k, Patch (S.charSet K) k → k ≤ n+2) (r : R) :
    ∀ k, Patch (S.charSet (colon K r)) k → k ≤ n+2 :=
  fun k h => hk k (h.mono (S.containment ac (S.shift basis K r)))

theorem subClosed (B C : Form n) (ac : (ambient B C).AlmostCommutative)
    (basis : (ambient B C).FiniteBasis) : SubClosed B C :=
  closed (ambient B C) ac basis

theorem planeClosed (ac : plane.AlmostCommutative) (basis : plane.FiniteBasis) :
    PlaneClosed := by
  intro J hj r
  simpa only [plane_char] using! closed plane ac basis J (by rw [plane_char]; exact hj) r

end HGM.T5.Inheritance
