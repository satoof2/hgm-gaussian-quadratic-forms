module

public import HGM.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith

@[expose] public section
set_option maxHeartbeats 1000000


namespace HGM

open Filter Topology

variable {k : ℕ} {s : Spectrum k} {g : Gap k} {u : Moments k} {x y : ℝ}

private theorem along_y (p : (x, y) ∈ region s g) :
    ∀ᶠ b in 𝓝 y, (x, b) ∈ region s g :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((region_open s g).eventually_mem p)

private theorem ibp_x (p : (x, y) ∈ region s g) (d : Partials u x y)
    (ibp : OnRegion s g (IBP s u)) (i : Fin k) :
    u.T i x y = s.mult i * dx u.F x y - 2 * dx (u.T i) x y - 2 * s.lam i * u.M i x y := by
  have rhs := ((d.Fx.const_mul (s.mult i : ℝ)).sub ((d.Tx i).const_mul 2)).sub
    ((d.Sx i).const_mul (2 * s.lam i))
  apply (d.Gx i).unique
  apply rhs.congr_of_eventuallyEq
  have ev : ∀ᶠ a in 𝓝 x, (a, y) ∈ region s g :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      ((region_open s g).eventually_mem p)
  exact ev.mono fun _ ha => ibp ha i

theorem T_x (p : (x, y) ∈ region s g) (d : Partials u x y)
    (ibp : OnRegion s g (IBP s u)) (i : Fin k) :
    dx (u.T i) x y = (s.mult i * dx u.F x y - u.T i x y) / 2 - s.lam i * u.M i x y := by
  linarith only [ibp_x p d ibp i]

theorem T_y (d : Partials u x y) (i : Fin k) : dy (u.T i) x y = u.M i x y :=
  (d.Ty i).deriv

theorem S_x (d : Partials u x y) (i : Fin k) : dx (u.S i) x y = u.M i x y :=
  (d.Sx i).deriv

theorem S_y (p : (x, y) ∈ region s g) (d : Partials u x y)
    (ibp : OnRegion s g (IBP s u)) (i : Fin k) :
    dy (u.S i) x y = ((s.mult i * dy u.F x y - u.S i x y) / 2 - u.M i x y) / s.lam i := by
  have rhs := ((d.Fy.const_mul (s.mult i : ℝ)).sub ((d.Ty i).const_mul 2)).sub
    ((d.Sy i).const_mul (2 * s.lam i))
  have eq := (d.Gy i).unique (rhs.congr_of_eventuallyEq
    ((along_y p).mono fun _ hb => ibp hb i))
  apply (eq_div_iff (s.lam_ne_zero i)).mpr
  linarith only [eq]

/-- Since Tᵢ,y = Mᵢ, this is the mixed partial exchange needed for Tᵢ. -/
def MixedT (u : Moments k) (x y : ℝ) : Prop :=
  ∀ i, HasDerivAt (dx (u.T i) x) (dx (u.M i) x y) y

theorem transport_of_ibp (p : (x, y) ∈ region s g) (d : OnRegion s g (Partials u))
    (ibp : OnRegion s g (IBP s u)) (mixed : MixedT u x y) : Transport s u x y := by
  intro i
  have rhs := (((d p).Fxy.const_mul (s.mult i : ℝ)).sub ((mixed i).const_mul 2)).sub
    (((d p).My i).const_mul (2 * s.lam i))
  have eq := ((d p).Ty i).unique (rhs.congr_of_eventuallyEq
    ((along_y p).mono fun _ hb => ibp_x hb (d hb) ibp i))
  linarith only [eq]

theorem M_y (p : (x, y) ∈ region s g) (tr : Transport s u x y)
    (sc : Scaling s u x y) (i : Fin k) :
    dy (u.M i) x y = (s.mult i * u.f x y / 2 - s.h x * u.M i x y) / (s.lam i - z x y) := by
  apply (eq_div_iff (lam_sub_z_ne_zero p i)).mpr
  linarith only [tr i, sc i]

theorem M_x (sc : Scaling s u x y) (i : Fin k) :
    dx (u.M i) x y = (s.h x - 1 / 2) * u.M i x y - z x y * dy (u.M i) x y :=
  eq_sub_of_add_eq (sc i)

theorem M_x_explicit (p : (x, y) ∈ region s g) (tr : Transport s u x y)
    (sc : Scaling s u x y) (i : Fin k) :
    dx (u.M i) x y = (s.h x - 1 / 2) * u.M i x y -
      z x y * ((s.mult i * u.f x y / 2 - s.h x * u.M i x y) / (s.lam i - z x y)) := by
  rw [M_x sc i, M_y p tr sc i]

end HGM
