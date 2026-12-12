module

public import HGM.P1.Setup
public import HGM.Derivation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
namespace HGM.P1

variable {k : ℕ} {s : Spectrum k} (p : Ray s) (m n : Moments k)

/-- The chain rule needs joint differentiability, beyond the partials of L1. -/
structure RadialData : Prop where
  partials : OnRegion s p.gap (Partials m)
  ibp : OnRegion s p.gap (IBP s m)
  fy : OnRegion s p.gap fun r y =>
    dy m.F r y = (∑ i, s.lam i * m.S i r y) / y
  joint : ∀ i, OnRegion s p.gap fun r y =>
    DifferentiableAt ℝ (Function.uncurry (m.S i)) (r, y)

def Sray (r : ℝ) : Vec k := (WithLp.equiv 2 _).symm fun i => m.S i r (p.z*r)
def Mray (r : ℝ) : Vec k := (WithLp.equiv 2 _).symm fun i => m.M i r (p.z*r)
def deltaS := u (Sray p m) (Sray p n)
def deltaM := u (Mray p m) (Mray p n)

def forward (r : ℝ) : Mat k :=
  r⁻¹ • Matrix.vecMulVec (fun i => a s i / s.lam i) s.lam - (p.z/2) • invΛ s

def forcing : Mat k := 1 - p.z • invΛ s

variable {p m n} {r t : ℝ}

theorem ray_mem (p : Ray s) (hr : 0 < r) : (r,p.z*r) ∈ region s p.gap :=
  ⟨hr, mul_lt_mul_of_pos_right p.lower hr, mul_lt_mul_of_pos_right p.upper hr⟩

theorem radial_S (hm : RadialData p m) (hr : 0 < r) (i : Fin k) :
    HasDerivAt (fun q => Sray p m q i)
      (m.M i r (p.z*r) + p.z *
        (((s.mult i * dy m.F r (p.z*r) - m.S i r (p.z*r))/2 - m.M i r (p.z*r)) /
          s.lam i)) r := by
  have h := ray_mem p hr
  have d := hm.partials h
  have D := (hm.joint i h).hasFDerivAt
  let L := fderiv ℝ (Function.uncurry (m.S i)) (r,p.z*r)
  have hx : L (1,0) = dx (m.S i) r (p.z*r) :=
    (D.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk
      (hasDerivAt_const r (p.z*r)))).deriv.symm
  have hy : L (0,1) = dy (m.S i) r (p.z*r) :=
    (D.comp_hasDerivAt (p.z*r) ((hasDerivAt_const (p.z*r) r).prodMk
      (hasDerivAt_id' (p.z*r)))).deriv.symm
  have line := D.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk
    ((hasDerivAt_id' r).const_mul p.z))
  have e : ((1,p.z*1) : ℝ × ℝ) = (1,0) + p.z • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [← S_y h d hm.ibp i, ← S_x d i, ← hx, ← hy, ← smul_eq_mul, ← map_smul,
    ← map_add, ← e]
  exact line

theorem delta_c (hm : RadialData p m) (hn : RadialData p n) (hr : 0 < r) :
    dy m.F r (p.z*r) - dy n.F r (p.z*r) =
      (∑ i, s.lam i * deltaS p m n r i) / (p.z*r) := by
  rw [hm.fy (ray_mem p hr), hn.fy (ray_mem p hr), ← sub_div, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rfl

theorem forward_apply (p : Ray s) (r : ℝ) (b : Vec k) (i : Fin k) :
    op (forward p r) b i =
      r⁻¹ * (a s i / s.lam i * ∑ j, s.lam j * b j) -
      p.z/2 * ((s.lam i)⁻¹ * b i) := by
  change (forward p r).mulVec (fun j => b j) i = _
  simp only [forward, invΛ, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, mul_assoc, Finset.mul_sum]

theorem forcing_apply (p : Ray s) (b : Vec k) (i : Fin k) :
    op (forcing p) b i = b i - p.z * ((s.lam i)⁻¹ * b i) := by
  change (forcing p).mulVec (fun j => b j) i = _
  simp only [forcing, invΛ, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]

private theorem vec_deriv {f : ℝ → Vec k} {b : Vec k}
    (h : ∀ i, HasDerivAt (fun q => f q i) (b i) r) : HasDerivAt f b r := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
  have d : HasDerivAt (fun q => e (f q)) (e b) r := hasDerivAt_pi.mpr h
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r d

theorem perturbation (hm : RadialData p m) (hn : RadialData p n) (hr : 0 < r) :
    HasDerivAt (deltaS p m n)
      (op (forward p r) (deltaS p m n r) + op (forcing p) (deltaM p m n r)) r := by
  apply vec_deriv
  intro i
  have d := (radial_S hm hr i).sub (radial_S hn hr i)
  change HasDerivAt _ (op (forward p r) (deltaS p m n r) i +
    op (forcing p) (deltaM p m n r) i) r
  rw [forward_apply, forcing_apply, ← div_mul_cancel₀
    (∑ j, s.lam j * deltaS p m n r j) (mul_pos (z_pos p) hr).ne', ← delta_c hm hn hr]
  convert! d using 1
  simp only [deltaS, deltaM, u, Sray, Mray, PiLp.sub_apply, a]
  simp only [div_eq_mul_inv]
  rw [← mul_assoc _ p.z r, ← mul_assoc _ _ r, mul_comm _ r,
    ← mul_assoc, inv_mul_cancel₀ hr.ne']
  ring!


theorem homogeneous (hm : RadialData p m) (hn : RadialData p n) (hr : 0 < r)
    (common : Mray p m r = Mray p n r) :
    HasDerivAt (deltaS p m n) (op (forward p r) (deltaS p m n r)) r := by
  simpa only [deltaM, u, common, sub_self, map_zero, add_zero] using perturbation hm hn hr

theorem reverse_generator (p : Ray s) (t : ℝ) : B p t = -forward p (x p t) := by
  unfold B forward
  rw [neg_sub]

theorem reverse_perturbation (hm : RadialData p m) (hn : RadialData p n)
    (ht : t ∈ time p) :
    HasDerivAt (fun q => deltaS p m n (x p q))
      (op (B p t) (deltaS p m n (x p t)) - op (forcing p) (deltaM p m n (x p t))) t := by
  have dx : HasDerivAt (x p) (-1) t := (hasDerivAt_id' t).const_sub p.x₀
  have h := (perturbation hm hn (x_pos p ht)).scomp t dx
  rw [neg_one_smul, neg_add, ← sub_eq_add_neg] at h
  rw [reverse_generator]
  simpa only [op, map_neg, neg_apply] using! h

theorem reverse_solution (hm : RadialData p m) (hn : RadialData p n)
    (common : ∀ t ∈ time p, Mray p m (x p t) = Mray p n (x p t)) :
    IsSolution p (fun t => deltaS p m n (x p t)) := by
  intro t ht
  have h := (reverse_perturbation hm hn ht).hasDerivWithinAt (s := time p)
  simpa only [deltaM, u, common t ht, sub_self, map_zero, sub_zero] using! h

end HGM.P1
