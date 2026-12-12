module

public import HGM.System
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option maxHeartbeats 1000000


namespace HGM
noncomputable section

variable {k r : ℕ} {x y : ℝ} {s : Spectrum k} {g : Gap k}

namespace Flat

variable {b : Spectrum (r+1)} {gap : Gap (r+1)} {V : ℝ → ℝ → Full (r+1)}

private theorem ratio {N D : ℝ → ℝ} {t n d : ℝ} (hn : HasDerivAt N n t)
    (hd : HasDerivAt D d t) (nz : D t ≠ 0) :
    HasDerivAt (fun u => N u / D u) ((n - d * (N t / D t)) / D t) t := by
  convert! hn.div hd nz using 1
  field_simp


private theorem fx_y (h : FullSystem b x y V) :
    HasDerivAt (fun u => fullRhs b x u (V x u) .x .F) (density x (V x y)) y := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h.2 .y (.T i))).div_const x

private theorem fy_x (p : (x,y) ∈ region b gap) (h : FullSystem b x y V) :
    HasDerivAt (fun t => fullRhs b t y (V t y) .y .F) (density x (V x y)) x := by
  have c := h.1
  unfold residual at c
  simp_rw [sub_mul] at c
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] at c
  have e : (∑ i, b.lam i * V x y (.M i)) / y = density x (V x y) := by
    rw [c]
    unfold z density
    have hx := x_ne_zero p
    have hy := y_ne_zero p
    field_simp

  rw [← e]
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (h.2 .x (.S i)).const_mul (b.lam i))).div_const y

private theorem transport (p : (x,y) ∈ region s g) (v : Full k) (i : Fin k) :
    fullRhs s x y v .x (.M i) + s.lam i * mY s x y v i =
      (s.mult i * density x v - v (.M i)) / 2 := by
  have eq : (s.lam i - z x y) * mY s x y v i =
      s.mult i * density x v / 2 - s.h x * v (.M i) :=
    mul_div_cancel₀ _ (lam_sub_z_ne_zero p i)
  simp only [fullRhs]
  linarith only [eq]

def fy (s : Spectrum k) (x y : ℝ) (v : Full k) := (∑ i, mY s x y v i) / x

def myy (s : Spectrum k) (x y : ℝ) (v : Full k) (i : Fin k) :=
  (s.mult i * fy s x y v / 2 - s.h x * mY s x y v i -
    -(1 / x) * mY s x y v i) / (s.lam i - z x y)

private theorem density_x (p : (x,y) ∈ region b gap) (h : FullSystem b x y V) :
    HasDerivAt (fun t => density t (V t y))
      ((b.h x - 1 / 2 - 1 / x) * density x (V x y) - z x y * fy b x y (V x y)) x := by
  have hx := x_ne_zero p
  have e := ratio (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h.2 .x (.M i)))
    (hasDerivAt_id' x) hx
  convert! e using 1
  simp only [fullRhs, Axis.slice, Axis.atPoint, density, fy, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem my_y (p : (x,y) ∈ region b gap) (h : FullSystem b x y V) (i : Fin (r+1)) :
    HasDerivAt (fun u => mY b x u (V x u) i) (myy b x y (V x y) i) y := by
  have df := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h.2 .y (.M j))).div_const x
  exact ratio (((df.const_mul (b.mult i : ℝ)).div_const 2).sub
    ((h.2 .y (.M i)).const_mul (b.h x))) ((z_y x y).const_sub (b.lam i))
    (lam_sub_z_ne_zero p i)

private theorem h_x (p : (x,y) ∈ region s g) : HasDerivAt s.h (-(s.h x / x)) x := by
  have hx := x_ne_zero p
  convert! ratio (hasDerivAt_const x ((s.n : ℝ) - 2)) ((hasDerivAt_id' x).const_mul 2)
    (mul_ne_zero two_ne_zero hx) using 1
  unfold Spectrum.h
  field_simp
  ring

-- The radial derivative of M_y has one extra factor of 1/x.
private theorem radial {n f m h z l q u : ℝ} (x : ℝ) (nz : l - z ≠ 0)
    (e : q = (n * f / 2 - h * m) / (l - z)) :
    (n * ((h - 1 / 2 - 1 / x) * f - z * u) / 2 -
      (-(h / x) * m + h * ((h - 1 / 2) * m - z * q)) - -(-(z / x)) * q) / (l - z) =
    (h - 1 / 2) * q - (1 / x * q + z *
      ((n * u / 2 - h * q - -(1 / x) * q) / (l - z))) := by
  have eq := (eq_div_iff nz).mp e
  rw [div_eq_iff nz]
  simp only [sub_mul, add_mul, mul_assoc z, div_mul_cancel₀ _ nz]
  linear_combination -(h - 1 / 2 - 1 / x) * eq

private theorem my_x (p : (x,y) ∈ region b gap) (h : FullSystem b x y V) (i : Fin (r+1)) :
    HasDerivAt (fun t => mY b t y (V t y) i)
      ((b.h x - 1 / 2) * mY b x y (V x y) i -
        (1 / x * mY b x y (V x y) i + z x y * myy b x y (V x y) i)) x := by
  have e := ratio ((((density_x p h).const_mul (b.mult i : ℝ)).div_const 2).sub
    ((h_x p).mul (h.2 .x (.M i)))) ((z_x p).const_sub (b.lam i)) (lam_sub_z_ne_zero p i)
  convert! e using 1
  exact (radial (q := mY b x y (V x y) i) (n := b.mult i) (f := density x (V x y))
    (h := b.h x) (m := V x y (.M i)) (u := fy b x y (V x y)) x
    (lam_sub_z_ne_zero p i) rfl).symm

def mixed (s : Spectrum k) (x y : ℝ) (v : Full k) : Full k
  | .F => density x v
  | .T i => fullRhs s x y v .x (.M i)
  | .S i => mY s x y v i
  | .M i => (s.h x - 1 / 2) * mY s x y v i -
      (1 / x * mY s x y v i + z x y * myy s x y v i)

theorem cross (p : (x,y) ∈ region b gap) (h : FullSystem b x y V) (i : FullIndex (r+1)) :
    HasDerivAt (fun u => fullRhs b x u (V x u) .x i) (mixed b x y (V x y) i) y ∧
    HasDerivAt (fun t => fullRhs b t y (V t y) .y i) (mixed b x y (V x y) i) x := by
  cases i with
  | F => exact ⟨fx_y h, fy_x p h⟩
  | T i =>
    refine ⟨?_, h.2 .x (.M i)⟩
    have e := ((((fx_y h).const_mul (b.mult i : ℝ)).sub (h.2 .y (.T i))).div_const 2).sub
      ((h.2 .y (.M i)).const_mul (b.lam i))
    rw [mixed, eq_sub_of_add_eq (transport p (V x y) i)]
    exact e
  | S i =>
    refine ⟨h.2 .y (.M i), ?_⟩
    have e := (((((fy_x p h).const_mul (b.mult i : ℝ)).sub (h.2 .x (.S i))).div_const 2).sub
      (h.2 .x (.M i))).div_const (b.lam i)
    convert! e using 1
    apply (eq_div_iff (b.lam_ne_zero i)).mpr
    change mY b x y (V x y) i * b.lam i =
      (b.mult i * density x (V x y) - V x y (.M i)) / 2 - fullRhs b x y (V x y) .x (.M i)
    linarith only [transport p (V x y) i]
  | M i =>
    exact ⟨((h.2 .y (.M i)).const_mul (b.h x - 1 / 2)).sub
      ((z_y x y).mul (my_y p h i)), my_x p h i⟩

private theorem rational_diff {D : Set (ℝ × ℝ)} {f : Field2} (p : (x,y) ∈ D)
    (h : RationalOn D f) (a : Axis) :
    DifferentiableAt ℝ (a.slice x y f) (a.atPoint x y) := by
  cases a <;> induction h with
  | const => exact differentiableAt_const _
  | X => first | exact differentiableAt_const _ | exact differentiableAt_id
  | Y => first | exact differentiableAt_const _ | exact differentiableAt_id
  | sub _ _ hf hg => exact hf.sub hg
  | mul _ _ hf hg => exact hf.mul hg
  | div _ _ nz hf hg => exact hf.div hg (nz p)
  | sum _ ih => exact DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => ih i

abbrev Idx (r : ℕ) := ReducedIndex (r+1)
abbrev Mat (r : ℕ) := Matrix (Idx r) (Idx r) ℝ

def partialMatrix (b : Spectrum (r+1)) (x y : ℝ) (a d : Axis) : Mat r :=
  Matrix.of fun i j => deriv (d.slice x y (fun t u => systemMatrix t u b a i j))
    (d.atPoint x y)

theorem entry_deriv (p : (x,y) ∈ region b gap) (a d : Axis) (i j : Idx r) :
    HasDerivAt (d.slice x y (fun t u => systemMatrix t u b a i j))
      (partialMatrix b x y a d i j) (d.atPoint x y) :=
  (rational_diff p (matrix_rational b gap a i j) d).hasDerivAt

-- Realize the prescribed first derivatives at one point without assuming a local solution.
def trial (b : Spectrum (r+1)) (x y : ℝ) (j : Idx r) (t u : ℝ) : Reduced (r+1) :=
  fun i => unitVec j i + (t-x) * P x y b i j + (u-y) * Q x y b i j

theorem trial_value (j : Idx r) : trial b x y j x y = unitVec j := by
  funext i
  simp [trial]

private theorem col (A : Mat r) (i j : Idx r) : A.mulVec (unitVec j) i = A i j := by
  simp [Matrix.mulVec, dotProduct, unitVec]

theorem trial_system (b : Spectrum (r+1)) (x y : ℝ) (j : Idx r) :
    ReducedSystem b x y (trial b x y j) := by
  intro a i
  rw [trial_value, col]
  cases a
  · simpa [Axis.slice, Axis.atPoint, trial, P] using
      ((((hasDerivAt_id' x).sub_const x).mul_const (P x y b i j)).const_add (unitVec j i))
  · simpa [Axis.slice, Axis.atPoint, trial, Q] using
      ((((hasDerivAt_id' y).sub_const y).mul_const (Q x y b i j)).const_add (unitVec j i))

private theorem action_deriv {A : ℝ → Mat r} {W : ℝ → Reduced (r+1)}
    {B C : Mat r} {t : ℝ} {i j : Idx r}
    (ha : ∀ l, HasDerivAt (fun u => A u i l) (B i l) t)
    (hw : ∀ l, HasDerivAt (fun u => W u l) (C l j) t) (e : W t = unitVec j) :
    HasDerivAt (fun u => (A u).mulVec (W u) i) (B i j + (A t * C) i j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (ha l).mul (hw l))
  rw [Finset.sum_add_distrib, e] at h
  change HasDerivAt _ (B.mulVec (unitVec j) i + (A t * C) i j) t at h
  rw [col] at h
  exact h

def keep : Idx r → FullIndex (r+1)
  | .F => .F
  | .T i => .T i
  | .S i => .S i
  | .M i => .M (Fin.castSucc (n := r) i)

private theorem action (b : Spectrum (r+1)) (x y : ℝ) (a : Axis)
    (w : Reduced (r+1)) (i : Idx r) :
    (systemMatrix x y b a).mulVec w i =
      fullRhs b x y (restore b x y w) a (keep i) := by
  rw [matrix_action]
  cases i <;> rfl

def common (b : Spectrum (r+1)) (x y : ℝ) : Mat r :=
  Matrix.of fun i j => mixed b x y (restore b x y (unitVec j)) (keep i)

theorem cross_entries (p : (x,y) ∈ region b gap) (i j : Idx r) :
    partialMatrix b x y .x .y i j + (P x y b * Q x y b) i j = common b x y i j ∧
    partialMatrix b x y .y .x i j + (Q x y b * P x y b) i j = common b x y i j := by
  have h := trial_system b x y j
  have hc := cross p (restore_system p h) (keep i)
  rw [trial_value] at hc
  have ht (a : Axis) (l : Idx r) := h a l
  simp only [trial_value, col] at ht
  constructor
  · have e := action_deriv (A := fun u => systemMatrix x u b .x)
      (W := trial b x y j x) (B := partialMatrix b x y .x .y) (C := Q x y b)
      (i := i) (j := j) (t := y) (entry_deriv p .x .y i) (ht .y) (trial_value j)
    simp_rw [action] at e
    exact e.unique hc.1
  · have e := action_deriv (A := fun t => systemMatrix t y b .y)
      (W := fun t => trial b x y j t y) (B := partialMatrix b x y .y .x) (C := P x y b)
      (i := i) (j := j) (t := x) (entry_deriv p .y .x i) (ht .x) (trial_value j)
    simp_rw [action] at e
    exact e.unique hc.2

theorem P_y (p : (x,y) ∈ region b gap) (i j : Idx r) :
    HasDerivAt (fun u => P x u b i j) ((common b x y - P x y b * Q x y b) i j) y := by
  rw [Matrix.sub_apply, ← (cross_entries p i j).1, add_sub_cancel_right]
  exact entry_deriv p .x .y i j

theorem Q_x (p : (x,y) ∈ region b gap) (i j : Idx r) :
    HasDerivAt (fun t => Q t y b i j) ((common b x y - Q x y b * P x y b) i j) x := by
  rw [Matrix.sub_apply, ← (cross_entries p i j).2, add_sub_cancel_right]
  exact entry_deriv p .y .x i j


-- Entry formulas with a fixed input vector. Only its restored last coordinate varies.
section Entries
variable (b : Spectrum (r+1)) (x y : ℝ) (w : Reduced (r+1)) (d : Axis)

def dm : Fin (r+1) → ℝ :=
  Fin.lastCases (motive := fun _ => ℝ)
    (((∑ i : Fin r, dz x y d * w (.M i)) +
      dz x y d * recoverLast b x y (fun i => w (.M i))) / (b.lam (Fin.last r) - z x y))
    (fun _ => 0)

def df := ((∑ i, dm b x y w d i) -
  (match d with | .x => 1 | .y => 0 : ℝ) * density x (restore b x y w)) / x

def dh := match d with
  | .x => -(b.h x / x)
  | .y => 0

def dmY (i : Fin (r+1)) :=
  (b.mult i * df b x y w d / 2 -
    (dh b x d * restore b x y w (.M i) + b.h x * dm b x y w d i) -
    -dz x y d * mY b x y (restore b x y w) i) / (b.lam i - z x y)

def diagonal : Idx r → ℝ
  | .F => match d with
    | .x => (0 - 1 * ((∑ i, w (.T i)) / x)) / x
    | .y => (0 - 1 * ((∑ i, b.lam i * w (.S i)) / y)) / y
  | .T i => match d with
    | .x => b.mult i * ((0 - 1 * ((∑ j, w (.T j)) / x)) / x) / 2 -
        b.lam i * dm b x y w d i
    | .y => dm b x y w d i
  | .S i => match d with
    | .x => dm b x y w d i
    | .y => (b.mult i * ((0 - 1 * ((∑ j, b.lam j * w (.S j)) / y)) / y) / 2 -
        dm b x y w d i) / b.lam i
  | .M i =>
    let j := Fin.castSucc (n := r) i
    match d with
    | .x => dh b x d * restore b x y w (.M j) +
        (b.h x - 1 / 2) * dm b x y w d j -
        (dz x y d * mY b x y (restore b x y w) j + z x y * dmY b x y w d j)
    | .y => dmY b x y w d j

variable {b x y}

private theorem restored_deriv (p : (x,y) ∈ region b gap) (i : Fin (r+1)) :
    HasDerivAt (d.slice x y (fun t u => restore b t u w (.M i)))
      (dm b x y w d i) (d.atPoint x y) := by
  induction i using Fin.lastCases with
  | cast i =>
    simp only [restore, dm, Fin.lastCases_castSucc]
    cases d <;> exact hasDerivAt_const _ _
  | last =>
    have hz : HasDerivAt (d.slice x y z) (dz x y d) (d.atPoint x y) := by
      cases d
      · exact z_x p
      · exact z_y x y
    have e := (HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin r => fun _ =>
      (hz.const_sub (b.lam i.castSucc)).mul_const (w (.M i))).neg
    have nz : b.lam (Fin.last r) - d.slice x y z (d.atPoint x y) ≠ 0 := by
      cases d <;> exact lam_sub_z_ne_zero p _
    have hd := ratio e (hz.const_sub _) nz
    simp only [restore_last]
    unfold dm
    simp
    simp at hd
    cases d <;> exact hd

private theorem dmY_deriv (p : (x,y) ∈ region b gap) (i : Fin (r+1)) :
    HasDerivAt (d.slice x y (fun t u => mY b t u (restore b t u w) i))
      (dmY b x y w d i) (d.atPoint x y) := by
  have sum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => restored_deriv w d p j
  have mi := restored_deriv w d p i
  cases d with
  | x =>
    have f := ratio sum (hasDerivAt_id' x) (x_ne_zero p)
    exact ratio (((f.const_mul (b.mult i : ℝ)).div_const 2).sub ((h_x p).mul mi))
      ((z_x p).const_sub _) (lam_sub_z_ne_zero p i)
  | y =>
    have f := ratio sum (hasDerivAt_const y x) (x_ne_zero p)
    exact ratio (((f.const_mul (b.mult i : ℝ)).div_const 2).sub
      ((hasDerivAt_const y (b.h x)).mul mi)) ((z_y x y).const_sub _) (lam_sub_z_ne_zero p i)

theorem diagonal_deriv (p : (x,y) ∈ region b gap) (i j : Idx r) :
    HasDerivAt (d.slice x y (fun t u => systemMatrix t u b d i j))
      (diagonal b x y (unitVec j) d i) (d.atPoint x y) := by
  let v := unitVec j
  have fx := ratio (hasDerivAt_const x (∑ l, v (.T l))) (hasDerivAt_id' x) (x_ne_zero p)
  have fy' := ratio (hasDerivAt_const y (∑ l, b.lam l * v (.S l))) (hasDerivAt_id' y)
    (y_ne_zero p)
  have m := restored_deriv v d p
  have q := dmY_deriv v d p
  cases i with
  | F => cases d; exact fx; exact fy'
  | T i =>
    cases d
    · exact ((((fx.const_mul (b.mult i : ℝ)).sub_const (v (.T i))).div_const 2).sub
        ((m i).const_mul (b.lam i)))
    · exact m i
  | S i =>
    cases d
    · exact m i
    · exact (((((fy'.const_mul (b.mult i : ℝ)).sub_const (v (.S i))).div_const 2).sub
        (m i)).div_const (b.lam i))
  | M i =>
    let l := Fin.castSucc (n := r) i
    cases d
    · exact (((h_x p).sub_const (1 / 2)).mul (m l)).sub ((z_x p).mul (q l))
    · exact q l

end Entries

end Flat

open Flat

/-- Vanishing curvature of the reduced connection on any spectral gap. -/
theorem flatness {b : Spectrum (r+1)} {gap : Gap (r+1)} (p : (x,y) ∈ region b gap) :
    partialMatrix b x y .x .y - partialMatrix b x y .y .x +
      P x y b * Q x y b - Q x y b * P x y b = 0 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply]
  obtain ⟨hx, hy⟩ := cross_entries p i j
  linarith only [hx, hy]

end
end HGM
