module
public import HGM.Examples.PolarSweep
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter HGM.Normal HGM.Examples.Polar
open scoped Topology
namespace HGM.Examples.Five
set_option maxHeartbeats 1200000

theorem moving {f g : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry f))
    (d : Continuous (Function.uncurry g)) (e : ∀ y t, HasDerivAt (fun r => f r t) (g y t) y)
    (a : ℝ) {b : ℝ → ℝ} {x v : ℝ} (db : HasDerivAt b v x) :
    HasDerivAt (fun r => ∫ t in a..b r, f r t)
      ((∫ t in a..b x, g x t) + v*f x (b x)) x := by
  have cf (r : ℝ) : Continuous (f r) := c.comp (continuous_const.prodMk continuous_id)
  have cg (r : ℝ) : Continuous (g r) := d.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := x-1) (b := x+1) |>.prod
    (isCompact_uIcc (a := a) (b := b x))).exists_bound_of_continuousOn d.continuousOn
  have A := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => M)
    (Icc_mem_nhds (show x-1 < x by linarith) (show x < x+1 by linarith))
    (Eventually.of_forall fun r => (cf r).aestronglyMeasurable)
    ((cf x).intervalIntegrable a (b x)) (cg x).aestronglyMeasurable
    (ae_of_all volume fun t ht r hr => hM (r,t) ⟨hr,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ fun t _ r _ => e r t)).2
  let m := fun r => ∫ t in (0:ℝ)..1, f r ((b r-b x)*t+b x)
  have cm : ContinuousAt m x := by
    have H := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun r : ℝ × ℝ => fun t => f r.1 ((r.2-b x)*t+b x))
      (c.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,(p.1.2-b x)*p.2+b x)) by fun_prop)) 0 1
    exact H.continuousAt.comp (continuousAt_id.prodMk db.continuousAt)
  have em (r : ℝ) : (b r-b x)*m r = ∫ t in b x..b r, f r t := by
    simp [m]
  have B : HasDerivAt (fun r => (b r-b x)*m r) (v*f x (b x)) x := by
    rw [hasDerivAt_iff_tendsto_slope, ← show m x = f x (b x) by simp [m]]
    have H := (hasDerivAt_iff_tendsto_slope.mp db).mul
      (cm.tendsto.mono_left nhdsWithin_le_nhds)
    exact H.congr (fun r => by simp [slope_def_field]; ring)
  apply (A.add B).congr_of_eventuallyEq
  filter_upwards with r
  simp only [Pi.add_apply, em]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((cf r).intervalIntegrable _ _) ((cf r).intervalIntegrable _ _)).symm

variable {x y : ℝ}
def v (x y : ℝ) := exp (-x/2)/(π*√(D x y))
def c (x y : ℝ) := 2-3*x/y
def beta (x y : ℝ) := arccos (c x y)
def L := 1/(2*π*√3)
def K (k : ℕ) (y t : ℝ) := L*cos t^k*exp (-y*(2-cos t)/6)
def I (k : ℕ) (x y : ℝ) := ∫ t in (0:ℝ)..beta x y, K k y t

theorem ay (p : Inside x y) : HasDerivAt (alpha x) (1/(2*√(D x y))) y := by
  have d := ((hasDerivAt_id' y).div_const x).const_sub 2
  have e : √(1-(2-y/x)^2) = √(D x y)/x := by
    rw [show 1-(2-y/x)^2 = D x y/x^2 by unfold D; field_simp [p.pos.ne']; ring,
      Real.sqrt_div p.dp.le, sqrt_sq p.pos.le]
  convert! ((hasDerivAt_arccos p.ratio.1.ne' p.ratio.2.ne).comp y d).div_const 2 using 1
  rw [e]; field_simp [p.pos.ne', (sqrt_pos.mpr p.dp).ne']

theorem Uy (p : Inside x y) : HasDerivAt (U x) (v x y/2) y := by
  convert! ((ay p).const_mul (exp (-x/2))).div_const π using 1
  unfold v; ring

theorem Fxy (b : Basis 0) (p : Inside x y) :
    HasDerivAt (fun r => deriv (fun t => F (model 0) b t r) x) (v x y/2) y := by
  apply (Uy p).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p.1,gt_mem_nhds p.2] with r l u
  exact (Fx b ⟨l,u⟩).deriv

theorem cr (p : Inside x y) : c x y ∈ Ioo (-1:ℝ) 1 := by
  unfold c
  constructor <;> linarith [(lt_div_iff₀ p.yp).mpr (show 1*y < 3*x by linarith [p.2]),
    (div_lt_iff₀ p.yp).mpr (show 3*x < 3*y by linarith [p.1])]

theorem sb (p : Inside x y) : √(1-c x y^2) = √3*√(D x y)/y := by
  rw [show 1-c x y^2 = 3*D x y/y^2 by unfold c D; field_simp [p.yp.ne']; ring,
    Real.sqrt_div (by have := p.dp; positivity), sqrt_sq p.yp.le, Real.sqrt_mul (by norm_num)]

theorem bx (p : Inside x y) : HasDerivAt (fun t => beta t y) (√3/√(D x y)) x := by
  have d := (((hasDerivAt_id' x).const_mul 3).div_const y).const_sub 2
  convert! (hasDerivAt_arccos (cr p).1.ne' (cr p).2.ne).comp x d using 1
  rw [sb p]
  field_simp [p.yp.ne', (sqrt_pos.mpr p.dp).ne']
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem by' (p : Inside x y) : HasDerivAt (beta x) (-x/y*(√3/√(D x y))) y := by
  have d := ((hasDerivAt_const y (3*x)).div (hasDerivAt_id' y) p.yp.ne').const_sub 2
  convert! (hasDerivAt_arccos (cr p).1.ne' (cr p).2.ne).comp y d using 1
  rw [sb p]
  field_simp [p.yp.ne', (sqrt_pos.mpr p.dp).ne']
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring

theorem boundary (p : Inside x y) (k : ℕ) :
    √3/√(D x y)*K k y (beta x y) = c x y^k*v x y/2 := by
  rw [K,beta,cos_arccos (cr p).1.le (cr p).2.le,
    show -y*(2-c x y)/6 = -x/2 by unfold c; field_simp [p.yp.ne']; ring]
  unfold L v
  field_simp

theorem Ix (p : Inside x y) (k : ℕ) :
    HasDerivAt (fun t => I k t y) (c x y^k*v x y/2) x := by
  have h : Continuous (K k y) := by unfold K; fun_prop
  rw [← boundary p, mul_comm]
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).comp x (bx p)


def R (y t : ℝ) := exp (-(y/h t)/2)/2/h t
def J (x y : ℝ) := -(2/π)*(∫ t in π/2..alpha x y, R y t)

theorem rc : Continuous (Function.uncurry R) := by
  have hc : Continuous h := by unfold h; fun_prop
  unfold Function.uncurry R
  fun_prop (disch := intro u; exact (hp _).ne')

theorem Jx (p : Inside x y) : HasDerivAt (fun t => J t y) (v x y/2) x := by
  have r : Continuous (R y) := rc.comp (continuous_const.prodMk continuous_id)
  have d := intervalIntegral.integral_hasDerivAt_right (r.intervalIntegrable (π/2) (alpha x y))
    r.stronglyMeasurable.stronglyMeasurableAtFilter r.continuousAt
  convert! (d.comp x (ax p)).const_mul (-(2/π)) using 1
  rw [R,cut p,div_div_cancel₀ p.yp.ne']
  unfold v
  field_simp [p.pos.ne',p.yp.ne']

theorem J_eq (p : Inside x y) : J x y = I 0 x y := by
  let a := y/3
  let f := fun t => J t y - I 0 t y
  have ha : a < x := by unfold a; linarith [p.2]
  have hf : ContinuousOn f (Icc a x) := by
    have r : Continuous (R y) := rc.comp (continuous_const.prodMk continuous_id)
    have k : Continuous (K 0 y) := by unfold K; fun_prop
    have ca : ContinuousOn (fun t => alpha t y) (Icc a x) := by
      unfold alpha
      fun_prop (disch := intro t ht; exact (lt_of_lt_of_le (show 0 < a from div_pos p.yp (by norm_num)) ht.1).ne')
    have cb : Continuous (fun t => beta t y) := by unfold beta c; fun_prop
    exact (continuousOn_const.mul ((intervalIntegral.continuous_primitive r.intervalIntegrable (π/2)).comp_continuousOn ca)).sub
      (((intervalIntegral.continuous_primitive k.intervalIntegrable 0).comp cb).continuousOn)
  have hd (t : ℝ) (ht : t ∈ Ioo a x) : HasDerivAt f 0 t := by
    have q : Inside t y := ⟨ht.2.trans p.1,by have := ht.1; unfold a at this; linarith⟩
    simpa using! (Jx q).sub (Ix q 0)
  obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ha hf hd
  have ea : f a = 0 := by
    have e₁ : 2-y/a = -1 := by unfold a; field_simp [p.yp.ne']; ring
    have e₂ : c a y = 1 := by unfold c a; field_simp [p.yp.ne']; ring
    simp [f,J,I,alpha,beta,e₁,e₂]
  exact sub_eq_zero.mp (show f x = 0 by
    rw [ea,sub_zero] at e
    exact (div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr ha.ne'))

theorem Fy (b : Basis 0) (p : Inside x y) : HasDerivAt (F (model 0) b x) (I 0 x y) y := by
  have hc : Continuous h := by unfold h; fun_prop
  have m := moving (f := fun r t => C (r/h t)) (g := R)
    (by unfold Function.uncurry C; fun_prop (disch := intro u; exact (hp _).ne')) rc
    (fun r t => by
      convert! (Cd (r/h t)).comp r ((hasDerivAt_id' r).div_const (h t)) using 1
      unfold R; ring) (π/2) (ay p)
  rw [← J_eq p]
  apply HasDerivAt.congr_of_eventuallyEq (f := fun r => 2/π*(alpha x r*C x -
    ∫ t in π/2..alpha x r, C (r/h t)))
  · convert! (((ay p).mul_const (C x)).sub m).const_mul (2/π) using 1
    rw [cut p, div_div_cancel₀ p.yp.ne', J]
    ring
  · filter_upwards [lt_mem_nhds p.1, gt_mem_nhds p.2] with r l u
    rw [splitF b ⟨l,u⟩, intervalIntegral.integral_symm, sub_eq_add_neg]


theorem kc (k : ℕ) : Continuous (Function.uncurry (K k)) := by
  unfold Function.uncurry K; fun_prop

theorem ki (k : ℕ) (y a : ℝ) : IntervalIntegrable (K k y) volume 0 a :=
  (show Continuous (K k y) from (kc k).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem Iy (p : Inside x y) (k : ℕ) :
    HasDerivAt (I k x) (-x/y*(c x y^k*v x y/2) - I k x y/3 + I (k+1) x y/6) y := by
  have m := moving (kc k) (g := fun r t => K (k+1) r t/6 - K k r t/3)
    (((kc (k+1)).div_const 6).sub ((kc k).div_const 3))
    (fun r t => by
      convert! (((((hasDerivAt_id' r).neg.mul_const (2-cos t)).div_const 6).exp).const_mul
        (L*cos t^k)) using 1
      simp only [K, Pi.neg_apply,pow_succ]; ring)
    0 (by' p)
  convert! m using 1
  rw [intervalIntegral.integral_sub ((ki (k+1) y _).div_const _) ((ki k y _).div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_div, mul_assoc (-x/y), boundary p]
  unfold I; ring

theorem eliminate (p : Inside x y) :
    I 1 x y - y/6*(I 0 x y-I 2 x y) = D x y/(2*y)*v x y := by
  have d (t : ℝ) : HasDerivAt (fun u => L*sin u*exp (-y*(2-cos u)/6))
      (K 1 y t - y/6*(K 0 y t-K 2 y t)) t := by
    convert! ((hasDerivAt_sin t).const_mul L).mul
      ((((hasDerivAt_cos t).const_sub 2).const_mul (-y)).div_const 6).exp using 1
    simp only [K, pow_zero, pow_one]
    linear_combination L*y*exp (-y*(2-cos t)/6)/6 * (sin_sq_add_cos_sq t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := beta x y) (fun t _ => d t)
    ((ki 1 y _).sub (((ki 0 y _).sub (ki 2 y _)).const_mul _))
  rw [intervalIntegral.integral_sub (ki 1 y _) (((ki 0 y _).sub (ki 2 y _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (ki 0 y _) (ki 2 y _)] at e
  unfold I
  rw [e,beta,sin_arccos,sb p,cos_arccos (cr p).1.le (cr p).2.le, sin_zero,
    show -y*(2-c x y)/6 = -x/2 by unfold c; field_simp [p.yp.ne']; ring]
  simp only [mul_zero,zero_mul,sub_zero]
  unfold L v
  field_simp [p.yp.ne',(sqrt_pos.mpr p.dp).ne']
  simp [sq_sqrt p.dp.le]


def dx (x y : ℝ) := 4*y-6*x
def dy (x y : ℝ) := 4*x-2*y
theorem Dx (x y : ℝ) : HasDerivAt (fun t => D t y) (dx x y) x := by
  convert! ((hasDerivAt_id' x).const_sub y).mul
    (((hasDerivAt_id' x).const_mul 3).sub_const y) using 1
  unfold dx; ring
theorem Dy (x y : ℝ) : HasDerivAt (D x) (dy x y) y := by
  convert! ((hasDerivAt_id' y).sub_const x).mul
    ((hasDerivAt_id' y).const_sub (3*x)) using 1
  unfold dy; ring

theorem vx (p : Inside x y) :
    HasDerivAt (fun t => v t y) (-(1+dx x y/D x y)/2*v x y) x := by
  convert! ((hasDerivAt_id' x).neg.div_const 2).exp.div
    (((Dx x y).sqrt p.dp.ne').const_mul π) (mul_ne_zero pi_pos.ne' (sqrt_pos.mpr p.dp).ne') using 1
  simp only [v, Pi.neg_apply]
  field_simp [p.dp.ne',(sqrt_pos.mpr p.dp).ne']
  rw [sq_sqrt p.dp.le]; ring

theorem vy (p : Inside x y) :
    HasDerivAt (v x) (-dy x y/(2*D x y)*v x y) y := by
  convert! (hasDerivAt_const y (exp (-x/2))).div
    (((Dy x y).sqrt p.dp.ne').const_mul π) (mul_ne_zero pi_pos.ne' (sqrt_pos.mpr p.dp).ne') using 1
  unfold v
  field_simp [p.dp.ne',(sqrt_pos.mpr p.dp).ne']
  rw [sq_sqrt p.dp.le]; ring

theorem Ux (p : Inside x y) :
    HasDerivAt (fun t => U t y) (-1/2*U x y + -y/(2*x)*v x y) x := by
  convert! ((((hasDerivAt_id' x).neg.div_const 2).exp.mul (ax p)).div_const π) using 1
  simp only [v,U,Pi.neg_apply]; ring

abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ
def P (x y : ℝ) : Mat :=
  !![0,1,0,0,0;
     0,-1/2,-y/(2*x),0,0;
     0,0,-(1+dx x y/D x y)/2,0,0;
     0,0,1/2,0,0;
     0,0,c x y/2,0,0]
def Q (x y : ℝ) : Mat :=
  !![0,0,0,1,0;
     0,0,1/2,0,0;
     0,0,-dy x y/(2*D x y),0,0;
     0,0,-x/(2*y),-1/3,1/6;
     0,0,D x y/(2*y^2)-c x y*x/(2*y),1/6,-1/3-1/y]

def W (b : Basis 0) (x y : ℝ) : Fin 5 → ℝ :=
  ![F (model 0) b x y,U x y,v x y,I 0 x y,I 1 x y]

theorem systemX (b : Basis 0) (p : Inside x y) (i : Fin 5) :
    HasDerivAt (fun t => W b t y i) ((P x y).mulVec (W b x y) i) x := by
  fin_cases i <;> simp [W,P,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · exact Fx b p
  · convert! Ux p using 1
  · convert! vx p using 1; ring
  · convert! Ix p 0 using 1; ring
  · convert! Ix p 1 using 1; ring

theorem systemY (b : Basis 0) (p : Inside x y) (i : Fin 5) :
    HasDerivAt (fun t => W b x t i) ((Q x y).mulVec (W b x y) i) y := by
  fin_cases i <;> simp [W,Q,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · exact Fy b p
  · convert! Uy p using 1; ring
  · exact vy p
  · convert! Iy p 0 using 1; ring
  · convert! Iy p 1 using 1
    have e := eliminate p
    field_simp [p.yp.ne'] at e ⊢
    linear_combination -3*e


def m (x y : ℝ) := -(4*D x y-dx x y*dy x y)/(2*D x y^2)
def Py (x y : ℝ) : Mat :=
  !![0,0,0,0,0;
     0,0,-1/(2*x),0,0;
     0,0,m x y,0,0;
     0,0,0,0,0;
     0,0,3*x/(2*y^2),0,0]
def Qx (x y : ℝ) : Mat :=
  !![0,0,0,0,0;
     0,0,0,0,0;
     0,0,m x y,0,0;
     0,0,-1/(2*y),0,0;
     0,0,dx x y/(2*y^2)-(-3/y*x+c x y)/(2*y),0,0]

theorem Py_deriv (p : Inside x y) (i j : Fin 5) :
    HasDerivAt (fun r => P x r i j) (Py x y i j) y := by
  fin_cases i <;> fin_cases j <;> simp [P,Py] <;> try exact hasDerivAt_const _ _
  · exact (hasDerivAt_id' y).neg.div_const _
  · have d : HasDerivAt (dx x) 4 y := by
      convert! ((hasDerivAt_id' y).const_mul 4).sub_const (6*x) using 1; ring
    convert! (((d.div (Dy x y) p.dp.ne').const_add 1).neg.div_const 2) using 1
    · funext t; simp only [Pi.neg_apply, Pi.div_apply]; ring
    · unfold m; ring
  · convert! (((hasDerivAt_const y (3*x)).div (hasDerivAt_id' y) p.yp.ne').const_sub 2).div_const 2 using 1
    ring

theorem Qx_deriv (p : Inside x y) (i j : Fin 5) :
    HasDerivAt (fun r => Q r y i j) (Qx x y i j) x := by
  fin_cases i <;> fin_cases j <;> simp [Q,Qx] <;> try exact hasDerivAt_const _ _
  · have d : HasDerivAt (fun r => dy r y) 4 x := by
      simpa [dy] using! ((hasDerivAt_id' x).const_mul 4).sub_const (2*y)
    convert! d.neg.div ((Dx x y).const_mul 2) (mul_ne_zero two_ne_zero p.dp.ne') using 1
    simp only [m,Pi.neg_apply]; ring
  · exact (hasDerivAt_id' x).neg.div_const _
  · have d : HasDerivAt (fun r => c r y) (-3/y) x := by
      convert! (((hasDerivAt_id' x).const_mul 3).div_const y).const_sub 2 using 1; ring
    convert! ((Dx x y).div_const (2*y^2)).sub ((d.mul (hasDerivAt_id' x)).div_const (2*y)) using 1
    ring

set_option maxHeartbeats 3000000 in
theorem curvature (p : Inside x y) :
    Py x y - Qx x y + P x y * Q x y - Q x y * P x y = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Py,Qx,P,Q,c] <;>
    field_simp [p.pos.ne',p.yp.ne',p.dp.ne'] <;>
    simp only [dx,dy,D] <;> ring

end HGM.Examples.Five
