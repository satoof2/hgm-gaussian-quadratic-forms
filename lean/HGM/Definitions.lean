module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace HGM

variable {k : ℕ}

structure Spectrum (k : ℕ) where
  two_le : 2 ≤ k
  lam : Fin k → ℝ
  pos : ∀ i, 0 < lam i
  ordered : StrictMono lam
  mult : Fin k → ℕ
  mult_pos : ∀ i, 0 < mult i

def Spectrum.n (s : Spectrum k) : ℕ := ∑ i, s.mult i

noncomputable def z (x y : ℝ) := y / x

noncomputable def Spectrum.h (s : Spectrum k) (x : ℝ) := ((s.n : ℝ) - 2) / (2 * x)

structure Gap (k : ℕ) where
  left : Fin k
  right : Fin k
  adjacent : left.val + 1 = right.val

variable (s : Spectrum k) (g : Gap k)

/-- Linear inequalities keep the domain open even though division is total in Lean. -/
def region : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ s.lam g.left * p.1 < p.2 ∧ p.2 < s.lam g.right * p.1}

theorem region_open : IsOpen (region s g) :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_fst).inter
    ((isOpen_lt ((continuous_const (y := s.lam g.left)).mul continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_const (y := s.lam g.right)).mul continuous_fst)))

variable {s g} {x y : ℝ}

theorem z_between (p : (x, y) ∈ region s g) :
    s.lam g.left < z x y ∧ z x y < s.lam g.right :=
  ⟨(lt_div_iff₀ p.1).2 p.2.1, (div_lt_iff₀ p.1).2 p.2.2⟩

theorem x_ne_zero (p : (x, y) ∈ region s g) : x ≠ 0 := ne_of_gt p.1

theorem y_ne_zero (p : (x, y) ∈ region s g) : y ≠ 0 :=
  ne_of_gt (lt_trans (mul_pos (s.pos g.left) p.1) p.2.1)

theorem Spectrum.lam_ne_zero (s : Spectrum k) (i : Fin k) : s.lam i ≠ 0 :=
  (s.pos i).ne'

theorem lam_sub_z_ne_zero (p : (x, y) ∈ region s g) (i : Fin k) :
    s.lam i - z x y ≠ 0 := by
  obtain ⟨lo, hi⟩ := z_between p
  apply sub_ne_zero.mpr
  rcases le_or_gt i g.left with h | h
  · exact ((s.ordered.monotone h).trans_lt lo).ne
  · have hr : g.right ≤ i := by
      change g.right.val ≤ i.val
      rw [← g.adjacent]
      exact h
    exact (hi.trans_le (s.ordered.monotone hr)).ne'

/-- Only the number of M coordinates changes under elimination. -/
inductive StateIndex (k m : ℕ)
  | F
  | T (i : Fin k)
  | S (i : Fin k)
  | M (i : Fin m)
  deriving DecidableEq, Fintype

abbrev FullIndex (k : ℕ) := StateIndex k k
abbrev ReducedIndex (k : ℕ) := StateIndex k (k - 1)

abbrev Field2 := ℝ → ℝ → ℝ

noncomputable def dx (u : Field2) (x y : ℝ) := deriv (fun t => u t y) x
noncomputable def dy (u : Field2) (x y : ℝ) := deriv (u x) y

structure Moments (k : ℕ) where
  F : Field2
  G : Fin k → Field2
  T : Fin k → Field2
  S : Fin k → Field2
  M : Fin k → Field2

noncomputable def Moments.f (u : Moments k) := dy (dx u.F)

variable (s g) (u : Moments k) (x y : ℝ)

/-- Pointwise assumptions can be required throughout a gap via OnRegion. -/
def OnRegion (P : ℝ → ℝ → Prop) :=
  ∀ ⦃a b : ℝ⦄, (a, b) ∈ region s g → P a b

structure Partials : Prop where
  Fx : HasDerivAt (fun t => u.F t y) (dx u.F x y) x
  Fy : HasDerivAt (u.F x) (dy u.F x y) y
  Fxy : HasDerivAt (dx u.F x) (u.f x y) y
  Fyx : HasDerivAt (fun t => dy u.F t y) (u.f x y) x
  Gx : ∀ i, HasDerivAt (fun t => u.G i t y) (u.T i x y) x
  Gy : ∀ i, HasDerivAt (u.G i x) (u.S i x y) y
  Tx : ∀ i, HasDerivAt (fun t => u.T i t y) (dx (u.T i) x y) x
  Ty : ∀ i, HasDerivAt (u.T i x) (u.M i x y) y
  Sx : ∀ i, HasDerivAt (fun t => u.S i t y) (u.M i x y) x
  Sy : ∀ i, HasDerivAt (u.S i x) (dy (u.S i) x y) y
  Mx : ∀ i, HasDerivAt (fun t => u.M i t y) (dx (u.M i) x y) x
  My : ∀ i, HasDerivAt (u.M i x) (dy (u.M i) x y) y

def IBP : Prop :=
  ∀ i, u.G i x y = s.mult i * u.F x y - 2 * u.T i x y - 2 * s.lam i * u.S i x y

def Transport : Prop :=
  ∀ i, dx (u.M i) x y + s.lam i * dy (u.M i) x y =
    (s.mult i * u.f x y - u.M i x y) / 2

def Scaling : Prop :=
  ∀ i, dx (u.M i) x y + z x y * dy (u.M i) x y =
    (s.h x - 1 / 2) * u.M i x y

structure Weights : Prop where
  Fx : dx u.F x y = (∑ i, u.T i x y) / x
  Fy : dy u.F x y = (∑ i, s.lam i * u.S i x y) / y
  f : u.f x y = (∑ i, u.M i x y) / x
  constraint : (∑ i, (s.lam i - z x y) * u.M i x y) = 0

end HGM
