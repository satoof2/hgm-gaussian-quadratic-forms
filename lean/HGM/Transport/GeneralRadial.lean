module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Localization.FractionRing

public import HGM.Transport.GeneralRegularity
public import HGM.P1.LowerBound
public import HGM.P1.UpperBound

@[expose] public section
noncomputable section
namespace HGM.Transport.General
open P1
variable {r : ℕ} {s : Spectrum (r+1)} (p : Ray s)
  (W V : ℝ → ℝ → Reduced (r+1))

def Solution := ∀ x y, (x,y) ∈ region s p.gap → ReducedSystem s x y W
def M (t : ℝ) (i : Fin (r+1)) := restore s t (p.z*t) (W t (p.z*t)) (.M i)

variable {p W V} {t : ℝ}

theorem rows (h : Solution p W) (ht : 0 < t) :
    HasDerivAt (fun a => W a (p.z*a))
      ((P t (p.z*t) s + p.z • Q t (p.z*t) s).mulVec (W t (p.z*t))) t := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  apply hasDerivAt_pi.mpr
  intro i
  have D := (reduced_differentiable h (ray_mem p ht) i).hasFDerivAt
  have dx := D.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (p.z*t)))
  have dy := D.comp_hasDerivAt (p.z*t) ((hasDerivAt_const (p.z*t) t).prodMk (hasDerivAt_id' _))
  have line := D.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).const_mul p.z))
  convert! line using 1
  rw [show ((1,p.z*1) : ℝ × ℝ) = (1,0) + p.z • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, dx.unique (h _ _ (ray_mem p ht) .x i),
    dy.unique (h _ _ (ray_mem p ht) .y i)]
  rfl

theorem M_difference (h : Solution p W) (k : Solution p V) (ht : 0 < t) (i : Fin (r+1)) :
    M p W t i - M p V t i = L s t p.x₀ * (M p W p.x₀ i - M p V p.x₀ i) := by
  unfold M
  rw [transport_M_general p.lower p.upper h ht p.start_pos,
    transport_M_general p.lower p.upper k ht p.start_pos, mul_sub]

theorem amplification : 1 < L unequal 2 1 := by
  have hn : unequal.n = 10 := by simp [Spectrum.n, unequal, Fin.sum_univ_two]
  have e := Real.add_one_le_exp (-((2:ℝ)-1)/2)
  rw [L, hn, show ((10:ℕ) : ℝ)/2-1 = (4:ℕ) by norm_num, Real.rpow_natCast]
  linarith

def diff (p : Ray s) (W V : ℝ → ℝ → Reduced (r+1)) (t : ℝ) : Vec (r+1) :=
  (WithLp.equiv 2 _).symm fun i => W t (p.z*t) (.S i) - V t (p.z*t) (.S i)

variable (h : Solution p W) (k : Solution p V) (common : M p W p.x₀ = M p V p.x₀)
include h k common

theorem diff_forward (ht : 0 < t) :
    HasDerivAt (diff p W V) (op (forward p t) (diff p W V t)) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (r+1) => ℝ)
  suffices d : HasDerivAt (fun q => e (diff p W V q)) (e (op (forward p t) (diff p W V t))) t from
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  apply hasDerivAt_pi.mpr
  intro i
  have d := (hasDerivAt_pi.mp (rows h ht) (.S i)).sub (hasDerivAt_pi.mp (rows k ht) (.S i))
  have eq : M p W t i = M p V t i := sub_eq_zero.mp (by
    rw [M_difference h k ht, common, sub_self, mul_zero])
  unfold M at eq
  simp only [P,Q,Matrix.add_mulVec,Matrix.smul_mulVec,matrix_action,rhs,reduce,
    fullRhs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq] at d
  change HasDerivAt _ (op (forward p t) (diff p W V t) i) t
  rw [forward_apply]
  convert! d using 1
  simp only [diff, WithLp.equiv_symm_apply, WithLp.ofLp_toLp, restore, mul_sub,
    Finset.sum_sub_distrib, a]
  have hz := z_pos p
  have hl := s.pos i
  field_simp
  ring

theorem diff_reverse : IsSolution p (fun q => diff p W V (x p q)) := by
  intro q hq
  have dx : HasDerivAt (x p) (-1) q := (hasDerivAt_id' q).const_sub p.x₀
  have d := (diff_forward h k common (x_pos p hq)).scomp q dx
  rw [reverse_generator]
  simpa only [neg_one_smul, op, map_neg, neg_apply] using!
    d.hasDerivWithinAt (s := time p)

theorem symmetric : IsWeightedSolution p (w p (diff p W V)) :=
  fun _ ht => weighted_solution (diff_reverse h k common) ht

theorem bounds : ∃ Φ, IsPropagator p Φ ∧ Propagates p Φ (diff p W V) ∧
    ∀ q ∈ time p, lowerBound p q ≤ sigmaMax (Φ q) ∧
      opNorm (Φ q) ≤ opNorm (invR s) * opNorm (R s) * Real.exp (γ p * q) := by
  obtain ⟨Φ,H,_⟩ := reverse p
  exact ⟨Φ,H,propagates p H (diff_reverse h k common),
    fun _ ht => ⟨H.lower_le_sigmaMax ht, propagator_bound H ht⟩⟩

omit h k common
open Flat

/-- The radial vector field acts on the residual even off its zero set. -/
theorem tangent_radial {n : ℕ} (b : Spectrum n) (x y : ℝ) (v : Full n) :
    ∑ i, (tangent b x y v .x i + z x y * tangent b x y v .y i) =
      (b.h x - 1/2) * residual b x y (fun i => v (.M i)) := by
  rw [residual, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tangent, dz, fullRhs]
  ring

theorem residual_deriv {n : ℕ} (b : Spectrum n) (c : ℝ) (m : ℝ → Fin n → ℝ)
    (ht : 0 < t) (d : ∀ i, HasDerivAt (fun a => m a i) ((b.h t - 1/2) * m t i) t) :
    HasDerivAt (fun a => residual b a (c*a) (m a))
      ((b.h t - 1/2) * residual b t (c*t) (m t)) t := by
  have D := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (d i).const_mul (b.lam i - c)
  simp only [residual, z, mul_div_cancel_right₀ _ ht.ne', Finset.mul_sum]
  apply HasDerivAt.congr_of_eventuallyEq _ (f := fun a => ∑ i, (b.lam i - c) * m a i)
  swap
  · convert! D using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · filter_upwards [lt_mem_nhds ht] with a ha
    simp [ne_of_gt ha]

abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- Every cleared numerator representing curvature on a sector vanishes identically. -/
theorem numerator_zero (p : Ray s) (N D : Poly) (i j : Idx r)
    (rep : ∀ u : Fin 2 → ℝ, (u 0,u 1) ∈ region s p.gap →
      MvPolynomial.eval u N = MvPolynomial.eval u D *
        (partialMatrix s (u 0) (u 1) .x .y - partialMatrix s (u 0) (u 1) .y .x +
          P (u 0) (u 1) s * Q (u 0) (u 1) s - Q (u 0) (u 1) s * P (u 0) (u 1) s) i j) :
    N = 0 := by
  obtain ⟨δ,hδ,H⟩ := Metric.isOpen_iff.mp (region_open s p.gap) _ (ray_mem p p.start_pos)
  let a : Fin 2 → ℝ := ![p.x₀,p.z*p.x₀]
  apply MvPolynomial.funext_set (fun l => Metric.ball (a l) δ)
    (fun l => by rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith))
  intro u hu
  have hp : (u 0,u 1) ∈ region s p.gap := H (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (hu 0 trivial) (hu 1 trivial))
  rw [rep u hp, flatness hp, Matrix.zero_apply, mul_zero, map_zero]

/-- In any polynomial fraction presentation regular on Ω, the formal curvature is zero. -/
theorem formal_flatness (p : Ray s) (N D : Matrix (Idx r) (Idx r) Poly)
    (rep : ∀ i j, ∀ u : Fin 2 → ℝ, (u 0,u 1) ∈ region s p.gap →
      MvPolynomial.eval u (N i j) = MvPolynomial.eval u (D i j) *
        (partialMatrix s (u 0) (u 1) .x .y - partialMatrix s (u 0) (u 1) .y .x +
          P (u 0) (u 1) s * Q (u 0) (u 1) s - Q (u 0) (u 1) s * P (u 0) (u 1) s) i j) :
    (Matrix.of fun i j => algebraMap Poly (FractionRing Poly) (N i j) /
      algebraMap Poly (FractionRing Poly) (D i j)) = 0 := by
  ext i j
  rw [Matrix.of_apply, numerator_zero p _ _ i j (rep i j), map_zero, zero_div, Matrix.zero_apply]

end HGM.Transport.General
