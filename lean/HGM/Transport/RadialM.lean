module

public import HGM.System
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
namespace HGM.Transport

variable {r : ℕ} (s : Spectrum (r + 1))

def L (x x₀ : ℝ) : ℝ :=
  (x / x₀) ^ ((s.n : ℝ) / 2 - 1) * Real.exp (-(x - x₀) / 2)

def weight (x : ℝ) : ℝ :=
  x ^ ((s.n : ℝ) / 2 - 1) * Real.exp (-x / 2)

variable {x x₀ : ℝ}

theorem weight_ratio (hx : 0 < x) (h₀ : 0 < x₀) :
    weight s x / weight s x₀ = L s x x₀ := by
  unfold weight L
  rw [Real.div_rpow hx.le h₀.le, show -(x-x₀)/2 = -x/2 - -x₀/2 by ring,
    Real.exp_sub, div_mul_div_comm]

theorem weight_deriv (hx : 0 < x) :
    HasDerivAt (weight s) ((s.h x - 1/2) * weight s x) x := by
  have d := (Real.hasDerivAt_rpow_const (p := (s.n : ℝ)/2 - 1) (Or.inl hx.ne')).mul
    (((hasDerivAt_id' x).neg.div_const 2).exp)
  convert! d using 1
  simp only [Pi.neg_apply]
  unfold weight Spectrum.h
  rw [Real.rpow_sub_one hx.ne' ((s.n : ℝ)/2 - 1)]
  field_simp
  ring

theorem scalar_transport {f : ℝ → ℝ}
    (d : ∀ t, 0 < t → HasDerivAt f ((s.h t - 1/2) * f t) t)
    (hx : 0 < x) (h₀ : 0 < x₀) : f x = L s x x₀ * f x₀ := by
  have pos (t : ℝ) (ht : 0 < t) : 0 < weight s t := by unfold weight; positivity
  have zero (t : ℝ) (ht : 0 < t) : HasDerivAt (fun q => f q / weight s q) 0 t := by
    convert! (d t ht).div (weight_deriv s ht) (pos t ht).ne' using 1
    ring
  have eq : f x / weight s x = f x₀ / weight s x₀ :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (f := fun q => f q / weight s q)
      (fun t ht => (zero t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (zero t ht).deriv) hx h₀
  rw [← weight_ratio s hx h₀, (div_eq_iff (pos x hx).ne').mp eq]
  ring

variable {s} {c : ℝ} {V : ℝ → ℝ → Full (r + 1)}

theorem radial_M (hx : 0 < x) (sys : FullSystem s x (c*x) V) (i : Fin (r+1))
    (joint : DifferentiableAt ℝ (fun p : ℝ × ℝ => V p.1 p.2 (.M i)) (x,c*x)) :
    HasDerivAt (fun t => V t (c*t) (.M i))
      ((s.h x - 1/2) * V x (c*x) (.M i)) x := by
  have D := joint.hasFDerivAt
  have dx := D.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (c*x)))
  have dy := D.comp_hasDerivAt (c*x) ((hasDerivAt_const (c*x) x).prodMk (hasDerivAt_id' (c*x)))
  have line := D.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk ((hasDerivAt_id' x).const_mul c))
  convert! line using 1
  rw [show ((1,c*1) : ℝ × ℝ) = (1,0) + c • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, dx.unique (sys.2 .x (.M i)), dy.unique (sys.2 .y (.M i))]
  simp [fullRhs, z, hx.ne']

variable {g : Gap (r+1)} {W : ℝ → ℝ → Reduced (r+1)}

/-- Only the retained M entries need joint differentiability. -/
theorem restored_radial_M (p : (x,c*x) ∈ region s g)
    (sys : ReducedSystem s x (c*x) W)
    (joint : ∀ j, DifferentiableAt ℝ (fun q : ℝ × ℝ => W q.1 q.2 (.M j)) (x,c*x))
    (i : Fin (r+1)) :
    HasDerivAt (fun t => restore s t (c*t) (W t (c*t)) (.M i))
      ((s.h x - 1/2) * restore s x (c*x) (W x (c*x)) (.M i)) x := by
  apply radial_M p.1 (restore_system p sys)
  induction i using Fin.lastCases with
  | cast j => simpa [restore] using! joint j
  | last =>
    simp only [restore_last, recoverLast]
    have dz : DifferentiableAt ℝ (fun q : ℝ × ℝ => z q.1 q.2) (x,c*x) :=
      by
        unfold z
        simp only [div_eq_mul_inv]
        exact differentiableAt_snd.mul (differentiableAt_fst.inv (x_ne_zero p))
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul
    · apply DifferentiableAt.neg
      apply DifferentiableAt.fun_sum
      intro j _
      exact ((differentiableAt_const (s.lam j.castSucc)).sub dz).mul (joint j)
    · exact ((differentiableAt_const (s.lam (Fin.last r))).sub dz).inv (lam_sub_z_ne_zero p _)

theorem transport_M (lo : s.lam g.left < c) (hi : c < s.lam g.right)
    (sys : ∀ t, 0 < t → ReducedSystem s t (c*t) W)
    (joint : ∀ t, 0 < t → ∀ j,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => W q.1 q.2 (.M j)) (t,c*t))
    (hx : 0 < x) (h₀ : 0 < x₀) (i : Fin (r+1)) :
    restore s x (c*x) (W x (c*x)) (.M i) =
      L s x x₀ * restore s x₀ (c*x₀) (W x₀ (c*x₀)) (.M i) := by
  apply scalar_transport s (f := fun t => restore s t (c*t) (W t (c*t)) (.M i)) _ hx h₀
  intro t ht
  exact restored_radial_M (g := g)
    ⟨ht, mul_lt_mul_of_pos_right lo ht, mul_lt_mul_of_pos_right hi ht⟩
    (sys t ht) (joint t ht) i

end HGM.Transport
