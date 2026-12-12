module

public import HGM.Constraints
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Sum

@[expose] public section
set_option maxHeartbeats 1000000


namespace HGM
noncomputable section

variable {r k : ℕ}

theorem reduced_card (s : Spectrum k) : Fintype.card (ReducedIndex k) = 3 * k := by
  let e : ReducedIndex k ≃ Unit ⊕ Fin k ⊕ Fin k ⊕ Fin (k - 1) :=
    { toFun := fun
        | .F => .inl ()
        | .T i => .inr (.inl i)
        | .S i => .inr (.inr (.inl i))
        | .M i => .inr (.inr (.inr i))
      invFun := fun
        | .inl _ => .F
        | .inr (.inl i) => .T i
        | .inr (.inr (.inl i)) => .S i
        | .inr (.inr (.inr i)) => .M i
      left_inv := by rintro (_|_|_|_) <;> rfl
      right_inv := by rintro (_|_|_|_) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have := s.two_le
  omega

inductive Axis | x | y

abbrev Full (k : ℕ) := FullIndex k → ℝ
abbrev Reduced (k : ℕ) := ReducedIndex k → ℝ

variable (s : Spectrum k) (x y : ℝ) (v : Full k)

def density := (∑ i, v (.M i)) / x

def mY (i : Fin k) :=
  (s.mult i * density x v / 2 - s.h x * v (.M i)) / (s.lam i - z x y)

def fullRhs (a : Axis) : Full k
  | .F => match a with
    | .x => (∑ i, v (.T i)) / x
    | .y => (∑ i, s.lam i * v (.S i)) / y
  | .T i => match a with
    | .x => (s.mult i * ((∑ j, v (.T j)) / x) - v (.T i)) / 2 - s.lam i * v (.M i)
    | .y => v (.M i)
  | .S i => match a with
    | .x => v (.M i)
    | .y => ((s.mult i * ((∑ j, s.lam j * v (.S j)) / y) - v (.S i)) / 2 -
        v (.M i)) / s.lam i
  | .M i => match a with
    | .x => (s.h x - 1 / 2) * v (.M i) - z x y * mY s x y v i
    | .y => mY s x y v i

variable (b : Spectrum (r + 1))

def rhs (a : Axis) (w : Reduced (r + 1)) :=
  reduce (fullRhs b x y (restore b x y w) a)

def unitVec (j : ReducedIndex (r + 1)) : Reduced (r + 1) :=
  fun i => if i = j then 1 else 0

def systemMatrix (a : Axis) : Matrix (ReducedIndex (r + 1)) (ReducedIndex (r + 1)) ℝ :=
  Matrix.of fun i j => rhs x y b a (unitVec j) i

def P := systemMatrix x y b .x
def Q := systemMatrix x y b .y

-- A row acts by the dot product with its values on coordinate vectors.
def Row (w : Reduced (r + 1)) (f : Reduced (r + 1) → ℝ) :=
  f w = ∑ j, f (unitVec j) * w j

theorem restore_last (w : Reduced (r + 1)) :
    restore b x y w (.M (Fin.last r)) = recoverLast b x y (fun i => w (.M i)) := by
  simp [restore]

namespace Row
variable {w : Reduced (r + 1)} {f g : Reduced (r + 1) → ℝ}

theorem coord (i : ReducedIndex (r + 1)) : Row w (fun v => v i) := by
  simp [Row, unitVec]

theorem sub (hf : Row w f) (hg : Row w g) : Row w (fun v => f v - g v) := by
  simp only [Row, sub_mul, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) hf hg

theorem mul (c : ℝ) (hf : Row w f) : Row w (fun v => c * f v) := by
  unfold Row at *
  dsimp only
  rw [hf, Finset.mul_sum]
  simp only [mul_assoc]

theorem div (c : ℝ) (hf : Row w f) : Row w (fun v => f v / c) := by
  simpa only [div_eq_inv_mul] using mul c⁻¹ hf

theorem sum {n : ℕ} {F : Fin n → Reduced (r + 1) → ℝ}
    (h : ∀ i, Row w (F i)) : Row w (fun v => ∑ i, F i v) := by
  unfold Row at *
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem neg (hf : Row w f) : Row w (fun v => -f v) := by
  simpa only [neg_one_mul] using mul (-1) hf

theorem restored (i : FullIndex (r + 1)) : Row w (fun v => restore b x y v i) := by
  cases i with
  | M i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [restore_last, recoverLast]
      apply div; apply neg; apply sum; intro; apply mul; apply coord
    | cast i => simp only [restore, Fin.lastCases_castSucc]; exact coord _
  | _ => exact coord _

end Row

theorem matrix_action (a : Axis) (w : Reduced (r + 1)) :
    (systemMatrix x y b a).mulVec w = rhs x y b a w := by
  funext i
  symm
  change Row w (fun v => rhs x y b a v i)
  cases i <;> cases a <;> simp only [rhs, reduce, fullRhs, mY, density] <;>
    repeat' first | apply Row.restored | apply Row.sub | apply Row.div | apply Row.mul |
      apply Row.sum | intro

-- Rational expressions with real coefficients and no poles on D.
inductive RationalOn (D : Set (ℝ × ℝ)) : Field2 → Prop
  | const (c : ℝ) : RationalOn D (fun _ _ => c)
  | X : RationalOn D (fun x _ => x)
  | Y : RationalOn D (fun _ y => y)
  | sub {f g} : RationalOn D f → RationalOn D g → RationalOn D (fun x y => f x y - g x y)
  | mul {f g} : RationalOn D f → RationalOn D g → RationalOn D (fun x y => f x y * g x y)
  | div {f g} : RationalOn D f → RationalOn D g →
      (∀ ⦃x y⦄, (x,y) ∈ D → g x y ≠ 0) → RationalOn D (fun x y => f x y / g x y)
  | sum {n : ℕ} {f : Fin n → Field2} : (∀ i, RationalOn D (f i)) →
      RationalOn D (fun x y => ∑ i, f i x y)

variable (g : Gap (r + 1))

private theorem restore_rational (w : Reduced (r + 1)) (i : FullIndex (r + 1)) :
    RationalOn (region b g) (fun x y => restore b x y w i) := by
  cases i with
  | M i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [restore_last, recoverLast, neg_eq_zero_sub]
      have hz : RationalOn (region b g) z := .div .Y .X (fun _ _ p => x_ne_zero p)
      apply RationalOn.div _ (.sub (.const _) hz) (fun _ _ p => lam_sub_z_ne_zero p _)
      apply RationalOn.sub (.const _)
      apply RationalOn.sum
      intro i
      exact .mul (.sub (.const _) hz) (.const _)
    | cast i => simp only [restore, Fin.lastCases_castSucc]; exact .const _
  | _ => exact .const _

theorem matrix_rational (a : Axis) (i j : ReducedIndex (r + 1)) :
    RationalOn (region b g) (fun x y => systemMatrix x y b a i j) := by
  have hz : RationalOn (region b g) z := .div .Y .X (fun _ _ p => x_ne_zero p)
  have hh : RationalOn (region b g) (fun x _ => b.h x) :=
    .div (.const _) (.mul (.const 2) .X) (fun _ _ p => mul_ne_zero two_ne_zero (x_ne_zero p))
  change RationalOn _ (fun x y => rhs x y b a (unitVec j) i)
  cases i <;> cases a <;> simp only [rhs, reduce, fullRhs, mY, density] <;>
    repeat' first
      | apply restore_rational
      | exact hz
      | exact hh
      | apply RationalOn.const
      | apply RationalOn.X
      | apply RationalOn.Y
      | apply RationalOn.div
      | apply RationalOn.mul
      | apply RationalOn.sub
      | apply RationalOn.sum
      | exact fun _ _ p => x_ne_zero p
      | exact fun _ _ p => y_ne_zero p
      | exact fun _ _ p => lam_sub_z_ne_zero p _
      | exact fun _ _ _ => b.lam_ne_zero _
      | exact fun _ _ _ => two_ne_zero
      | intro

variable {b g x y}

def dz (x y : ℝ) : Axis → ℝ
  | .x => -(z x y / x)
  | .y => 1 / x

-- Tangency includes the derivative of the weights.
def tangent (s : Spectrum k) (x y : ℝ) (v : Full k) (a : Axis) (i : Fin k) :=
  -dz x y a * v (.M i) + (s.lam i - z x y) * fullRhs s x y v a (.M i)

private theorem tangent_y {s : Spectrum k} {g : Gap k} (p : (x,y) ∈ region s g) :
    ∑ i, tangent s x y v .y i = 0 := by
  have step (i : Fin k) : tangent s x y v .y i =
      (s.mult i : ℝ) * (density x v / 2) - (s.h x + 1 / x) * v (.M i) := by
    simp only [tangent, dz, fullRhs, mY, mul_div_cancel₀ _ (lam_sub_z_ne_zero p i)]
    ring
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold Spectrum.h Spectrum.n density
  rw [Nat.cast_sum]
  have hx := x_ne_zero p
  field_simp
  ring

theorem tangent_sum {s : Spectrum k} {g : Gap k} (p : (x,y) ∈ region s g)
    (c : residual s x y (fun i => v (.M i)) = 0) (a : Axis) :
    ∑ i, tangent s x y v a i = 0 := by
  cases a with
  | y => exact tangent_y v p
  | x =>
    have step (i : Fin k) : tangent s x y v .x i =
        (s.h x - 1 / 2) * ((s.lam i - z x y) * v (.M i)) - z x y * tangent s x y v .y i := by
      simp only [tangent, dz, fullRhs]
      ring
    unfold residual at c
    simp_rw [step]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c, tangent_y v p,
      mul_zero, mul_zero, sub_zero]

def Axis.atPoint (a : Axis) (x y : ℝ) := match a with
  | .x => x
  | .y => y

def Axis.slice {E : Type} (a : Axis) (x y : ℝ) (f : ℝ → ℝ → E) : ℝ → E :=
  match a with
  | .x => fun t => f t y
  | .y => f x

def FullSystem (b : Spectrum (r + 1)) (x y : ℝ) (V : ℝ → ℝ → Full (r + 1)) :=
  residual b x y (fun i => V x y (.M i)) = 0 ∧
    ∀ a : Axis, ∀ i, HasDerivAt (a.slice x y (fun t u => V t u i))
      (fullRhs b x y (V x y) a i) (a.atPoint x y)

def ReducedSystem (b : Spectrum (r + 1)) (x y : ℝ) (W : ℝ → ℝ → Reduced (r + 1)) :=
  ∀ a : Axis, ∀ i, HasDerivAt (a.slice x y (fun t u => W t u i))
    ((systemMatrix x y b a).mulVec (W x y) i) (a.atPoint x y)

theorem project_system (p : (x,y) ∈ region b g) {V : ℝ → ℝ → Full (r + 1)}
    (h : FullSystem b x y V) : ReducedSystem b x y (fun t u => reduce (V t u)) := by
  intro a i
  rw [matrix_action]
  unfold rhs
  rw [restore_reduce p _ h.1]
  cases i with
  | F => exact h.2 a .F
  | T j => exact h.2 a (.T j)
  | S j => exact h.2 a (.S j)
  | M j => exact h.2 a (.M (Fin.castSucc (n := r) j))

private theorem quotient_deriv {N D : ℝ → ℝ} {t d m q : ℝ}
    (hn : HasDerivAt N (d * m + D t * q) t)
    (hd : HasDerivAt D d t) (nz : D t ≠ 0) (hm : N t / D t = m) :
    HasDerivAt (fun u => N u / D u) q t := by
  convert hn.div hd nz using 1
  rw [(div_eq_iff nz).mp hm]
  field_simp
  ring

theorem restore_system (p : (x,y) ∈ region b g) {W : ℝ → ℝ → Reduced (r + 1)}
    (h : ReducedSystem b x y W) :
    FullSystem b x y (fun t u => restore b t u (W t u)) := by
  refine ⟨restore_constraint p _, ?_⟩
  intro a i
  have hw := h a
  simp only [matrix_action, rhs] at hw
  cases i with
  | F => exact hw .F
  | T j => exact hw (.T j)
  | S j => exact hw (.S j)
  | M i =>
    induction i using Fin.lastCases with
    | cast j =>
      simp only [restore, Fin.lastCases_castSucc]
      exact hw (.M j)
    | last =>
      let v := restore b x y (W x y)
      let Z := a.slice x y z
      let t := a.atPoint x y
      have hz : HasDerivAt Z (dz x y a) t := by
        cases a
        · exact z_x p
        · exact z_y x y
      have zt : Z t = z x y := by cases a <;> rfl
      let U (i : Fin r) := a.slice x y (fun l m => W l m (.M i))
      have term (j : Fin r) : HasDerivAt (fun u => (b.lam j.castSucc - Z u) * U j u)
          (tangent b x y v a j.castSucc) t := by
        have ut : U j t = v (.M j.castSucc) := by
          simp only [v, restore, Fin.lastCases_castSucc]
          cases a <;> rfl
        have prod := (hz.const_sub (b.lam j.castSucc)).mul (hw (.M j))
        change HasDerivAt _ (-dz x y a * U j t + (b.lam j.castSucc - Z t) *
          fullRhs b x y v a (.M j.castSucc)) t at prod
        rw [ut, zt] at prod
        exact prod
      have hn := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => term j)).neg
      have total := tangent_sum v p (restore_constraint p _) a
      rw [Fin.sum_univ_castSucc] at total
      rw [add_eq_zero_iff_neg_eq.mp total] at hn
      let D := fun u => b.lam (Fin.last r) - Z u
      have nz : D t ≠ 0 := by
        unfold D
        rw [zt]
        exact lam_sub_z_ne_zero p _
      have last := quotient_deriv (D := D) (m := v (.M (Fin.last r)))
        (q := fullRhs b x y v a (.M (Fin.last r))) (t := t)
        (N := fun u => -(∑ j : Fin r, (b.lam j.castSucc - Z u) * U j u))
        (by unfold D; rw [zt]; exact hn) (hz.const_sub _) nz
        (by simp only [v, restore_last, recoverLast, D, zt]; cases a <;> rfl)
      simp only [restore_last, recoverLast]
      cases a <;> exact last

def Moments.state (u : Moments k) (x y : ℝ) : Full k
  | .F => u.F x y
  | .T i => u.T i x y
  | .S i => u.S i x y
  | .M i => u.M i x y

variable {u : Moments (r + 1)}

theorem moments_full (p : (x,y) ∈ region b g) (d : Partials u x y)
    (ibp : OnRegion b g (IBP b u)) (tr : Transport b u x y)
    (sc : Scaling b u x y) (w : Weights b u x y) : FullSystem b x y u.state := by
  refine ⟨w.constraint, ?_⟩
  intro a i
  cases i with
  | F =>
    cases a
    · simpa only [Axis.slice, Axis.atPoint, fullRhs, Moments.state, w.Fx] using d.Fx
    · simpa only [Axis.slice, Axis.atPoint, fullRhs, Moments.state, w.Fy] using d.Fy
  | T i =>
    cases a
    · have ht := d.Tx i
      rw [T_x p d ibp i, w.Fx] at ht
      exact ht
    · exact d.Ty i
  | S i =>
    cases a
    · exact d.Sx i
    · have hs := d.Sy i
      rw [S_y p d ibp i, w.Fy] at hs
      exact hs
  | M i =>
    cases a
    · have hm := d.Mx i
      rw [M_x_explicit p tr sc i, w.f] at hm
      exact hm
    · have hm := d.My i
      rw [M_y p tr sc i, w.f] at hm
      exact hm

theorem moments_reduced (p : (x,y) ∈ region b g) (d : OnRegion b g (Partials u))
    (ibp : OnRegion b g (IBP b u)) (mixed : MixedT u x y)
    (sc : Scaling b u x y) (w : Weights b u x y) :
    ReducedSystem b x y (fun t l => reduce (u.state t l)) :=
  project_system p (moments_full p (d p) ibp (transport_of_ibp p d ibp mixed) sc w)

end
end HGM
