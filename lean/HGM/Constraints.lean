module

public import HGM.Derivation
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 1000000


namespace HGM
noncomputable section

variable {k : ℕ} {s : Spectrum k} {g : Gap k} {x y : ℝ}

def residual (s : Spectrum k) (x y : ℝ) (m : Fin k → ℝ) :=
  ∑ i, (s.lam i - z x y) * m i

section Elimination

-- Write the number of eigenvalues as r + 1 to split off the last coordinate.
variable {r : ℕ} {a : Spectrum (r + 1)} {b : Gap (r + 1)}

def recoverLast (a : Spectrum (r + 1)) (x y : ℝ) (m : Fin r → ℝ) :=
  -(∑ i, (a.lam i.castSucc - z x y) * m i) / (a.lam (Fin.last r) - z x y)

theorem residual_zero_iff (p : (x, y) ∈ region a b) (m : Fin (r + 1) → ℝ) :
    residual a x y m = 0 ↔ m (Fin.last r) = recoverLast a x y (fun i => m i.castSucc) := by
  unfold residual recoverLast
  rw [Fin.sum_univ_castSucc, eq_div_iff (lam_sub_z_ne_zero p _), mul_comm (m (Fin.last r))]
  exact add_eq_zero_iff_neg_eq.trans eq_comm

def reduce (v : FullIndex (r + 1) → ℝ) : ReducedIndex (r + 1) → ℝ
  | .F => v .F
  | .T i => v (.T i)
  | .S i => v (.S i)
  | .M i => v (.M (Fin.castSucc (n := r) i))

def restore (a : Spectrum (r + 1)) (x y : ℝ) (v : ReducedIndex (r + 1) → ℝ) :
    FullIndex (r + 1) → ℝ
  | .F => v .F
  | .T i => v (.T i)
  | .S i => v (.S i)
  | .M i => Fin.lastCases (motive := fun _ => ℝ)
      (recoverLast a x y (fun j => v (.M j))) (fun j => v (.M j)) i

theorem reduce_restore (v : ReducedIndex (r + 1) → ℝ) :
    reduce (restore a x y v) = v := by
  funext j
  cases j <;> simp [reduce, restore]

theorem restore_constraint (p : (x, y) ∈ region a b) (v : ReducedIndex (r + 1) → ℝ) :
    residual a x y (fun i => restore a x y v (.M i)) = 0 := by
  rw [residual_zero_iff p]
  simp [restore]

theorem restore_reduce (p : (x, y) ∈ region a b) (v : FullIndex (r + 1) → ℝ)
    (c : residual a x y (fun i => v (.M i)) = 0) : restore a x y (reduce v) = v := by
  funext j
  cases j with
  | M i =>
    induction i using Fin.lastCases with
    | last => simpa [restore, reduce] using ((residual_zero_iff p _).mp c).symm
    | cast i => simp [restore, reduce]
  | _ => rfl

theorem restore_unique (p : (x, y) ∈ region a b) (v w : FullIndex (r + 1) → ℝ)
    (cv : residual a x y (fun i => v (.M i)) = 0)
    (cw : residual a x y (fun i => w (.M i)) = 0) (e : reduce v = reduce w) : v = w :=
  (restore_reduce p v cv).symm.trans
    ((congrArg (restore a x y) e).trans (restore_reduce p w cw))

end Elimination

variable {u : Moments k}

def constraint (s : Spectrum k) (u : Moments k) (x y : ℝ) :=
  residual s x y (fun i => u.M i x y)

theorem z_x (p : (x, y) ∈ region s g) :
    HasDerivAt (fun t => z t y) (-(z x y / x)) x := by
  have hx := x_ne_zero p
  convert! (hasDerivAt_const x y).fun_div (hasDerivAt_id' x) hx using 1
  simp [z, div_eq_mul_inv, pow_two]; ring


theorem z_y (x y : ℝ) : HasDerivAt (z x) (1 / x) y :=
  (hasDerivAt_id' y).div_const x

-- The y derivative of each summand includes the change of its weight.
private def termY (s : Spectrum k) (u : Moments k) (x y : ℝ) (i : Fin k) :=
  -(1 / x) * u.M i x y + (s.lam i - z x y) * dy (u.M i) x y

private theorem sum_termY (p : (x, y) ∈ region s g) (tr : Transport s u x y)
    (sc : Scaling s u x y) (hf : u.f x y = (∑ i, u.M i x y) / x) :
    ∑ i, termY s u x y i = 0 := by
  have step (i : Fin k) : termY s u x y i =
      (s.mult i : ℝ) * (u.f x y / 2) - (s.h x + 1 / x) * u.M i x y := by
    unfold termY
    rw [M_y p tr sc i, mul_div_cancel₀ _ (lam_sub_z_ne_zero p i)]
    ring
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hf]
  unfold Spectrum.h Spectrum.n
  rw [Nat.cast_sum]
  have hx := x_ne_zero p
  field_simp
  ring

theorem constraint_y (p : (x, y) ∈ region s g) (d : Partials u x y)
    (tr : Transport s u x y) (sc : Scaling s u x y)
    (hf : u.f x y = (∑ i, u.M i x y) / x) :
    HasDerivAt (constraint s u x) 0 y := by
  rw [← sum_termY p tr sc hf]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => (s.lam i - z x t) * u.M i x t)
    fun i _ => ((z_y x y).const_sub (s.lam i)).mul (d.My i)

theorem constraint_x (p : (x, y) ∈ region s g) (d : Partials u x y)
    (tr : Transport s u x y) (sc : Scaling s u x y)
    (hf : u.f x y = (∑ i, u.M i x y) / x) (c : constraint s u x y = 0) :
    HasDerivAt (fun t => constraint s u t y) 0 x := by
  have step (i : Fin k) :
      HasDerivAt (fun t => (s.lam i - z t y) * u.M i t y)
        ((s.h x - 1 / 2) * ((s.lam i - z x y) * u.M i x y) -
          z x y * termY s u x y i) x := by
    convert ((z_x p).const_sub (s.lam i)).mul (d.Mx i) using 1
    unfold termY
    rw [M_x sc i]
    ring
  have total := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => step i)
  unfold constraint residual at c
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c,
    sum_termY p tr sc hf, mul_zero, mul_zero, sub_zero] at total
  exact total

end
end HGM
