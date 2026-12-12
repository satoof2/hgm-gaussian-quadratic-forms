module

public import Mathlib.Tactic.Module
public import HGM.Transport.Fundamental
public import HGM.Flatness

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Set Filter
open scoped Matrix.Norms.L2Operator Topology
namespace HGM.Transport.Path

abbrev Pt := ℝ × ℝ
variable {k r : ℕ}

theorem convex_region (s : Spectrum k) (g : Gap k) : Convex ℝ (region s g) := by
  intro x hx y hy a b ha hb e
  obtain ⟨x₁,x₂,x₃⟩ := hx
  obtain ⟨y₁,y₂,y₃⟩ := hy
  simp only [region, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · subst a
    simp_all
  · refine ⟨?_,?_,?_⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos h x₁) (mul_nonneg hb y₁.le)
    · linarith only [mul_lt_mul_of_pos_left x₂ h, mul_le_mul_of_nonneg_left y₂.le hb]
    · linarith only [mul_lt_mul_of_pos_left x₃ h, mul_le_mul_of_nonneg_left y₃.le hb]

/-- Continuous divided differences on the whole product, including the diagonal. -/
def Factors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set Pt) (f : Pt → E) (X Y : Pt × Pt → E) :=
  ContinuousOn f D ∧ ContinuousOn X (D ×ˢ D) ∧ ContinuousOn Y (D ×ˢ D) ∧
    ∀ p ∈ D, ∀ q ∈ D, f p - f q = (p.1-q.1) • X (p,q) + (p.2-q.2) • Y (p,q)

theorem factors_rat {D : Set Pt} {f : Field2} (h : RationalOn D f) :
    ∃ X Y, Factors D (Function.uncurry f) X Y := by
  induction h with
  | const c => exact ⟨fun _ => 0, fun _ => 0, continuousOn_const, continuousOn_const,
      continuousOn_const, by simp⟩
  | X => exact ⟨fun _ => 1, fun _ => 0, continuous_fst.continuousOn, continuousOn_const,
      continuousOn_const, by simp⟩
  | Y => exact ⟨fun _ => 0, fun _ => 1, continuous_snd.continuousOn, continuousOn_const,
      continuousOn_const, by simp⟩
  | sub _ _ ih ij =>
    obtain ⟨x,y,c,u,v,e⟩ := ih
    obtain ⟨a,b,d,w,z,l⟩ := ij
    refine ⟨_, _, c.sub d, u.sub w, v.sub z, fun p hp q hq => ?_⟩
    have E := e p hp q hq; have L := l p hp q hq
    simp only [Function.uncurry, Pi.sub_apply, smul_sub] at E L ⊢
    linear_combination E - L
  | @mul f g _ _ ih ij =>
    obtain ⟨x,y,c,u,v,e⟩ := ih
    obtain ⟨a,b,d,w,z,l⟩ := ij
    have cp := c.comp (continuous_fst.continuousOn (s := D ×ˢ D)) (fun _ h => h.1)
    have dq := d.comp (continuous_snd.continuousOn (s := D ×ˢ D)) (fun _ h => h.2)
    refine ⟨_, _, c.mul d, (cp.mul w).add (dq.mul u), (cp.mul z).add (dq.mul v),
      fun p hp q hq => ?_⟩
    have E := e p hp q hq
    have L := l p hp q hq
    simp only [Function.comp_apply, Function.uncurry, Pi.add_apply, Pi.mul_apply,
      smul_eq_mul] at E L ⊢
    linear_combination g q.1 q.2 * E + f p.1 p.2 * L
  | @div f g _ _ nz ih ij =>
    obtain ⟨x,y,c,u,v,e⟩ := ih
    obtain ⟨a,b,d,w,z,l⟩ := ij
    have cd := c.div d (fun p hp => nz hp)
    have cq := cd.comp (continuous_snd.continuousOn (s := D ×ˢ D)) (fun _ h => h.2)
    have dp := d.comp (continuous_fst.continuousOn (s := D ×ˢ D)) (fun _ h => h.1)
    have ne : ∀ p ∈ D ×ˢ D, (Function.uncurry g ∘ Prod.fst) p ≠ 0 :=
      fun _ h => nz h.1
    refine ⟨_, _, cd, (u.sub (cq.mul w)).div dp ne, (v.sub (cq.mul z)).div dp ne,
      fun p hp q hq => ?_⟩
    have E := e p hp q hq
    have L := l p hp q hq
    simp only [Function.comp_apply, Function.uncurry, Pi.sub_apply, Pi.div_apply, Pi.mul_apply,
      smul_eq_mul] at E L ⊢
    field_simp [nz hp, nz hq]
    linear_combination g q.1 q.2 * E - f q.1 q.2 * L
  | sum _ ih =>
    choose x y h using ih
    refine ⟨fun p => ∑ i, x i p, fun p => ∑ i, y i p,
      continuousOn_finsetSum _ (fun i _ => (h i).1),
      continuousOn_finsetSum _ (fun i _ => (h i).2.1),
      continuousOn_finsetSum _ (fun i _ => (h i).2.2.1), fun p hp q hq => ?_⟩
    simp only [Function.uncurry, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).2.2.2 p hp q hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set Pt} {f : Pt → E} {X Y : Pt × Pt → E}
  {S : Set ℝ} {u : ℝ}

theorem deriv_factor {F G : ℝ → E} (c : ContinuousWithinAt G S u)
    (e : ∀ t ∈ S, F t - F u = (t-u) • G t) : HasDerivWithinAt F (G u) S u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (c.mono (sdiff_subset (t := {u}))).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, e t ht.1, inv_smul_smul₀ (sub_ne_zero.mpr ht.2)]

def line (o v : Pt) (t : ℝ) := o + t • v

theorem line_deriv (h : Factors D f X Y) (hd : IsOpen D) (o v : Pt) (t : ℝ)
    (m : line o v t ∈ D) :
    HasDerivAt (fun r => f (line o v r))
      (v.1 • X (line o v t, line o v t) + v.2 • Y (line o v t, line o v t)) t := by
  let L := line o v
  have c : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have cp := c.prodMk (continuous_const (y := L t))
  have ht : L ⁻¹' D ∈ 𝓝 t := c.continuousAt (hd.mem_nhds m)
  have dx := (h.2.1.continuousAt ((hd.prod hd).mem_nhds (show (L t,L t) ∈ D ×ˢ D from
    ⟨m,m⟩))).comp (x := t) cp.continuousAt
  have dy := (h.2.2.1.continuousAt ((hd.prod hd).mem_nhds (show (L t,L t) ∈ D ×ˢ D from
    ⟨m,m⟩))).comp (x := t) cp.continuousAt
  refine (deriv_factor (F := fun r => f (L r))
    ((dx.const_smul v.1).add (dy.const_smul v.2)).continuousWithinAt ?_).hasDerivAt ht
  intro r hr
  rw [h.2.2.2 _ hr _ m]
  simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply, L, line, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, add_sub_add_left_eq_sub, smul_add, smul_smul, sub_mul]

open Flat
variable {s : Spectrum (r+1)} {g : Gap (r+1)}
def coeff (s : Spectrum (r+1)) (a : Axis) (p : Pt) := systemMatrix p.1 p.2 s a

theorem coeff_factors (s : Spectrum (r+1)) (g : Gap (r+1)) (a : Axis) :
    ∃ X Y, Factors (region s g) (coeff s a) X Y := by
  choose x y h using fun i j => factors_rat (matrix_rational s g a i j)
  refine ⟨fun p => Matrix.of fun i j => x i j p, fun p => Matrix.of fun i j => y i j p,
    continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j => (h i j).1.domRestrict),
    continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j => (h i j).2.1.domRestrict),
    continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j => (h i j).2.2.1.domRestrict),
    fun p hp q hq => ?_⟩
  ext i j
  exact (h i j).2.2.2 p hp q hq

theorem diag {a : Axis} {X Y} (h : Factors (region s g) (coeff s a) X Y)
    {p : Pt} (m : p ∈ region s g) :
    X (p,p) = partialMatrix s p.1 p.2 a .x ∧ Y (p,p) = partialMatrix s p.1 p.2 a .y := by
  have dx := line_deriv h (region_open _ _) (0,p.2) (1,0) p.1 (by simpa [line] using! m)
  have dy := line_deriv h (region_open _ _) (p.1,0) (0,1) p.2 (by simpa [line] using! m)
  simp [line, Prod.mk_add_mk] at dx dy
  constructor
  · ext i j
    exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      dx).unique (entry_deriv m a .x i j)
  · ext i j
    exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      dy).unique (entry_deriv m a .y i j)

abbrev I := Icc (0:ℝ) 1
theorem i0 : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
theorem i1 : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩

section Algebra
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
def Ode (A F : ℝ → B) := ∀ t ∈ I, HasDerivWithinAt F (A t * F t) I t

theorem ode_unique {A F G : ℝ → B} (c : ContinuousOn A I)
    (d : Ode A F) (e : Ode A G) (h : F 0 = G 0) : EqOn F G I :=
  unique ((ContinuousLinearMap.mul ℝ B).continuous.comp_continuousOn c) i0 d e h

theorem forced {A H : ℝ → B} (c : ContinuousOn A I) (h : ContinuousOn H I) :
    ∃ F : ℝ → B, F 0 = 0 ∧ ∀ t ∈ I, HasDerivWithinAt F (A t * F t + H t) I t := by
  let fst := ContinuousLinearMap.fst ℝ B ℝ
  let snd := ContinuousLinearMap.snd ℝ B ℝ
  let L := fun t => (ContinuousLinearMap.inl ℝ B ℝ).comp ((ContinuousLinearMap.mul ℝ B (A t)).comp fst +
    snd.smulRight (H t))
  have cl : ContinuousOn L I := by
    have m := (ContinuousLinearMap.mul ℝ B).continuous.comp_continuousOn c
    have n := (ContinuousLinearMap.smulRightL ℝ (B × ℝ) B snd).continuous.comp_continuousOn h
    exact continuousOn_const.clm_comp ((m.clm_comp continuousOn_const).add n)
  obtain ⟨Y,e,d,_⟩ := solve cl i0 (0,1)
  have one : EqOn (fun t => (Y t).2) (fun _ => 1) I := by
    refine unique (A := fun _ => (0 : ℝ →L[ℝ] ℝ)) continuousOn_const i0
      (fun t ht => snd.hasFDerivAt.comp_hasDerivWithinAt t (d t ht))
      (fun t ht => hasDerivWithinAt_const _ _ _) (by simp [e])
  refine ⟨fun t => (Y t).1, by simp [e], fun t ht => ?_⟩
  have D := fst.hasFDerivAt.comp_hasDerivWithinAt t (d t ht)
  change HasDerivWithinAt (fun r => (Y r).1) (A t * (Y t).1 + (Y t).2 • H t) I t at D
  rw [show (Y t).2 = 1 from one ht, one_smul] at D
  exact D
end Algebra

section Variation
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {a b : ℝ}

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private theorem lift_family {A : ℝ × ℝ → B} (c : ContinuousOn A (I ×ˢ Icc a b)) :
    ∃ F : ℝ → C(Icc a b, B), ContinuousOn F I ∧
      ∀ t ∈ I, ∀ w : Icc a b, F t w = A (t,w) := by
  let G : C(I × Icc a b, B) := ⟨fun z => A (z.1,z.2),
    c.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.2,z.2.2⟩)⟩
  let P := projIcc (0:ℝ) 1 zero_le_one
  refine ⟨G.curry ∘ P, (G.curry.continuous.comp continuous_projIcc).continuousOn,
    fun t ht w => ?_⟩
  unfold Function.comp P
  rw [projIcc_of_mem _ ht]
  rfl

/-- Solve the divided-difference equation in the Banach space of continuous
parameter families. Evaluation at the diagonal gives the variation equation. -/
theorem variation {A D : ℝ × ℝ → B} {F : ℝ → ℝ → B} (hu : u ∈ Icc a b)
    (ca : ContinuousOn A (I ×ˢ Icc a b)) (cd : ContinuousOn D (I ×ˢ Icc a b))
    (diff : ∀ t ∈ I, ∀ w ∈ Icc a b, A (t,w) - A (t,u) = (w-u) • D (t,w))
    (init : ∀ w ∈ Icc a b, F w 0 = 1)
    (sol : ∀ w ∈ Icc a b, Ode (fun t => A (t,w)) (F w))
    {V : ℝ → B} (v0 : V 0 = 0)
    (dv : ∀ t ∈ I, HasDerivWithinAt V (A (t,u) * V t + D (t,u) * F u t) I t) :
    HasDerivWithinAt (fun w => F w 1) (V 1) (Icc a b) u := by
  classical
  have cf : ContinuousOn (F u) I := fun t ht => (sol u hu t ht).continuousWithinAt
  obtain ⟨L,cL,eL⟩ := lift_family ca
  obtain ⟨H,cH,eH⟩ := lift_family (cd.mul (cf.comp continuous_fst.continuousOn (fun _ h => h.1)))
  obtain ⟨G,g0,dg⟩ := forced cL cH
  have dg' (w : Icc a b) (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun r => G r w) (A (t,w) * G t w + D (t,w) * F u t) I t := by
    have d := (ContinuousMap.evalCLM ℝ w).hasFDerivAt.comp_hasDerivWithinAt t (dg t ht)
    change HasDerivWithinAt (fun r => G r w) (L t w * G t w + H t w) I t at d
    rw [eL t ht, eH t ht] at d
    exact d
  have cont (w : ℝ) (hw : w ∈ Icc a b) : ContinuousOn (fun t => A (t,w)) I :=
    ca.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,hw⟩)
  let U : Icc a b := ⟨u,hu⟩
  have de : Ode (fun t => A (t,u)) (fun t => G t U - V t) := by
    intro t ht
    have d := (dg' U t ht).sub (dv t ht)
    simp only [U, add_sub_add_right_eq_sub, ← mul_sub] at d
    exact d
  have z : Ode (fun t => A (t,u)) (fun _ => 0) :=
    fun t _ => by simpa using! (hasDerivWithinAt_const t I (0 : B))
  have eq : G 1 U = V 1 := sub_eq_zero.mp (ode_unique (cont u hu) de z (by simp [g0,v0]) i1)
  let Q := fun w => if h : w ∈ Icc a b then G 1 ⟨w,h⟩ else 0
  have cq : ContinuousOn Q (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert! (G 1).continuous using 1
    ext w
    change Q w = G 1 w; simp only [Q, dite_eq_left w.property]
  rw [← eq, show G 1 U = Q u by simp only [Q, dite_eq_left hu, U]]
  refine deriv_factor (cq u hu) fun w hw => ?_
  let W : Icc a b := ⟨w,hw⟩
  have ds : Ode (fun t => A (t,w)) (fun t => F u t + (w-u) • G t W) := by
    intro t ht
    have d := (sol u hu t ht).add ((dg' W t ht).const_smul (w-u))
    simp only [W, smul_add, ← smul_mul_assoc, diff t ht w hw |>.symm, sub_mul] at d
    rw [mul_add, mul_smul_comm]
    convert! d using 1
    rw [smul_mul_assoc]
    abel
  have e := ode_unique (cont w hw) (sol w hw) ds (by simp [init _ hw, init _ hu, g0]) i1
  change F w 1 = F u 1 + (w-u) • G 1 W at e
  simp only [e,Q,dite_eq_left hw,W,add_sub_cancel_left]
end Variation

def K (s : Spectrum (r+1)) (p v : Pt) :=
  v.1 • coeff s .x p + v.2 • coeff s .y p

structure Data (s : Spectrum (r+1)) (g : Gap (r+1)) where
  X : Axis → Pt × Pt → Mat r
  Y : Axis → Pt × Pt → Mat r
  fac : ∀ a, Factors (region s g) (coeff s a) (X a) (Y a)

theorem data_exists (s : Spectrum (r+1)) (g : Gap (r+1)) : Nonempty (Data s g) := by
  choose X Y h using coeff_factors s g
  exact ⟨⟨X,Y,h⟩⟩

variable (d : Data s g)
def DK (d : Data s g) (p q w v : Pt) :=
  v.1 • (w.1 • d.X .x (p,q) + w.2 • d.Y .x (p,q)) +
  v.2 • (w.1 • d.X .y (p,q) + w.2 • d.Y .y (p,q))

theorem flat (p v w : Pt) (m : p ∈ region s g) :
    DK d p p v w + K s p w * K s p v = DK d p p w v + K s p v * K s p w := by
  obtain ⟨xx,xy⟩ := diag (d.fac .x) m
  obtain ⟨yx,yy⟩ := diag (d.fac .y) m
  have H : partialMatrix s p.1 p.2 .x .y =
      partialMatrix s p.1 p.2 .y .x + coeff s .y p * coeff s .x p -
        coeff s .x p * coeff s .y p := by
    have h := flatness m
    change partialMatrix s p.1 p.2 .x .y - partialMatrix s p.1 p.2 .y .x +
      coeff s .x p * coeff s .y p - coeff s .y p * coeff s .x p = 0 at h
    rw [sub_eq_zero, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add] at h
    rw [h]; abel
  simp only [DK,K,xx,xy,yx,yy,H,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

theorem K_line (o v w : Pt) (t : ℝ) (m : line o v t ∈ region s g) :
    HasDerivAt (fun r => K s (line o v r) w)
      (DK d (line o v t) (line o v t) v w) t :=
  ((line_deriv (d.fac .x) (region_open _ _) o v t m).const_smul w.1).add
    ((line_deriv (d.fac .y) (region_open _ _) o v t m).const_smul w.2)

theorem K_cont {Z : Type*} [TopologicalSpace Z] {T : Set Z} {p v : Z → Pt}
    (cp : ContinuousOn p T) (cv : ContinuousOn v T) (m : MapsTo p T (region s g)) :
    ContinuousOn (fun z => K s (p z) (v z)) T := by
  obtain ⟨δ⟩ := data_exists s g
  exact (cv.fst.smul ((δ.fac .x).1.comp cp m)).add (cv.snd.smul ((δ.fac .y).1.comp cp m))

theorem DK_cont {Z : Type*} [TopologicalSpace Z] {T : Set Z} {p q w : Z → Pt} (v : Pt)
    (cp : ContinuousOn p T) (cq : ContinuousOn q T) (cw : ContinuousOn w T)
    (m : MapsTo p T (region s g)) (n : MapsTo q T (region s g)) :
    ContinuousOn (fun z => DK d (p z) (q z) (w z) v) T := by
  have mn : MapsTo (fun z => (p z,q z)) T (region s g ×ˢ region s g) :=
    fun _ h => ⟨m h,n h⟩
  have h := fun a => (cw.fst.smul ((d.fac a).2.1.comp (cp.prodMk cq) mn)).add
    (cw.snd.smul ((d.fac a).2.2.1.comp (cp.prodMk cq) mn))
  exact ((continuousOn_const (c := v.1)).smul (h .x)).add ((continuousOn_const (c := v.2)).smul (h .y))

theorem K_diff {o v z w : Pt} {t h : ℝ} (e : z - v = h • w)
    (m : line o z t ∈ region s g) (n : line o v t ∈ region s g) :
    K s (line o z t) z - K s (line o v t) v =
    h • (K s (line o z t) w + t • DK d (line o z t) (line o v t) w v) := by
  have eq : line o z t - line o v t = (h*t) • w := by
    unfold line; rw [add_sub_add_left_eq_sub, ← smul_sub, e, smul_smul, mul_comm]
  have H (a : Axis) := (d.fac a).2.2.2 _ m _ n
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  have zx := congrArg Prod.fst e
  have zy := congrArg Prod.snd e
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ex ey zx zy
  simp only [ex,ey] at H
  unfold K DK
  rw [sub_eq_iff_eq_add.mp zx, sub_eq_iff_eq_add.mp zy,
    sub_eq_iff_eq_add.mp (H .x), sub_eq_iff_eq_add.mp (H .y)]
  module

variable {o : Pt} {a b : ℝ} {γ : ℝ → Pt}

theorem chord_mem (ho : o ∈ region s g) {p : Pt} (hp : p ∈ region s g)
    {t : ℝ} (ht : t ∈ I) : line o (p-o) t ∈ region s g := by
  have h := convex_region s g ho hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [sub_smul,one_smul] at h
  convert! h using 1
  unfold line; rw [smul_sub]; abel

theorem chord_end (o p : Pt) : line o (p-o) 1 = p := by simp [line]

def Radial (s : Spectrum (r+1)) (g : Gap (r+1)) (o : Pt) (F : Pt → ℝ → Mat r) :=
  ∀ p ∈ region s g, F p 0 = 1 ∧ Ode (fun t => K s (line o (p-o) t) (p-o)) (F p)

theorem radial_exists (ho : o ∈ region s g) : ∃ F, Radial s g o F := by
  have ex (p : Pt) : ∃ f : ℝ → Mat r, p ∈ region s g →
      f 0 = 1 ∧ Ode (fun t => K s (line o (p-o) t) (p-o)) f := by
    by_cases hp : p ∈ region s g
    · have c : ContinuousOn (line o (p-o)) I :=
        continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      have ca := K_cont c (continuousOn_const (c := p-o)) (fun _ ht => chord_mem ho hp ht)
      obtain ⟨f,e,h,_⟩ := solve ((ContinuousLinearMap.mul ℝ (Mat r)).continuous.comp_continuousOn ca)
        i0 1
      exact ⟨f,fun _ => ⟨e,h⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose F h using ex
  exact ⟨F,h⟩

private theorem velocity {v : Pt} (c : ContinuousOn γ S) (h : HasDerivWithinAt γ v S u) :
    ∃ W : ℝ → Pt, ContinuousOn W S ∧ W u = v ∧ ∀ w, γ w - γ u = (w-u) • W w := by
  classical
  refine ⟨Function.update (slope γ u) u v, ?_, Function.update_self _ _ _, ?_⟩
  · intro w hw
    by_cases e : w = u
    · subst w
      exact continuousWithinAt_update_same.mpr (hasDerivWithinAt_iff_tendsto_slope.mp h)
    rw [continuousWithinAt_update_of_ne e]
    simp only [funext (slope_def_module γ u)]
    exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr e)).smul
      ((c w hw).sub continuousWithinAt_const)
  · intro w
    by_cases e : w = u
    · simp [e]
    rw [Function.update_of_ne e, slope_def_module, smul_inv_smul₀ (sub_ne_zero.mpr e)]

/-- The flatness identity turns the candidate endpoint variation into a solution
of the inhomogeneous equation along the chord. -/
theorem variational_ode (o v w : Pt) (m : ∀ t ∈ I, line o v t ∈ region s g)
    {F : ℝ → Mat r} (sol : Ode (fun t => K s (line o v t) v) F) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => (r • K s (line o v r) w) * F r)
      (K s (line o v t) v * ((t • K s (line o v t) w) * F t) +
        (K s (line o v t) w + t • DK d (line o v t) (line o v t) w v) * F t) I t := by
  have h := (((hasDerivAt_id' t).smul (K_line d o v w t (m t ht))).hasDerivWithinAt).mul
    (sol t ht)
  convert! h using 1
  have e := congrArg (fun M : Mat r => t • (M * F t)) (flat d _ v w (m t ht))
  simp only [Pi.smul_apply',one_smul, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add] at e ⊢
  rw [add_comm _ (K s (line o v t) w * F t), add_assoc, e]
  abel

theorem radial_deriv (ho : o ∈ region s g) {F} (h : Radial s g o F)
    (m : MapsTo γ (Icc a b) (region s g)) (c : ContinuousOn γ (Icc a b))
    (hu : u ∈ Icc a b) {v : Pt} (dv : HasDerivWithinAt γ v (Icc a b) u) :
    HasDerivWithinAt (fun w => F (γ w) 1) (K s (γ u) v * F (γ u) 1) (Icc a b) u := by
  obtain ⟨d⟩ := data_exists s g
  obtain ⟨W,cw,ew,dw⟩ := velocity c dv
  let R := I ×ˢ Icc a b
  let z := fun w => γ w - o
  let P := fun x : ℝ × ℝ => line o (z x.2) x.1
  let Q := fun x : ℝ × ℝ => line o (z u) x.1
  have cr : ContinuousOn Prod.fst R := continuous_fst.continuousOn
  have cz : ContinuousOn (fun x => z x.2) R :=
    (c.comp (continuous_snd.continuousOn (s := R)) (fun _ h => h.2)).sub continuousOn_const
  have cp : ContinuousOn P R := continuousOn_const.add (cr.smul cz)
  have cq : ContinuousOn Q R := continuousOn_const.add (cr.smul continuousOn_const)
  have cm : ContinuousOn (fun x => W x.2) R :=
    cw.comp continuous_snd.continuousOn (fun _ h => h.2)
  have mp : MapsTo P R (region s g) := fun _ hx => chord_mem ho (m hx.2) hx.1
  have mq : MapsTo Q R (region s g) := fun _ hx => chord_mem ho (m hu) hx.1
  have cd := (K_cont cp cm mp).add (cr.smul (DK_cont d (z u) cp cq cm mp mq))
  let V := fun t => (t • K s (line o (z u) t) v) * F (γ u) t
  have ev : V 1 = K s (γ u) v * F (γ u) 1 := by simp [V,z,chord_end]
  rw [← ev]
  refine variation (F := fun w => F (γ w)) hu (K_cont cp cz mp) cd ?_
    (fun w hw => (h _ (m hw)).1) (fun w hw => (h _ (m hw)).2)
    (by simp [V]) ?_
  · intro t ht w hw
    exact K_diff d (show z w - z u = (w-u) • W w by simp [z,dw])
      (chord_mem ho (m hw) ht) (chord_mem ho (m hu) ht)
  · intro t ht
    simp only [Pi.smul_apply',Pi.add_apply,P,Q,ew]
    exact variational_ode d o (z u) v (fun _ hr => chord_mem ho (m hu) hr)
      (h _ (m hu)).2 t ht

/-- A C¹ piece on an arbitrary compact interval, with one-sided derivatives
at the ends. The velocity may jump between consecutive pieces. -/
structure Piece (s : Spectrum (r+1)) (g : Gap (r+1)) (p q : Pt) where
  a : ℝ
  b : ℝ
  le : a ≤ b
  pos : ℝ → Pt
  vel : ℝ → Pt
  start : pos a = p
  finish : pos b = q
  inside : MapsTo pos (Icc a b) (region s g)
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt pos (vel t) (Icc a b) t
  cont : ContinuousOn vel (Icc a b)

variable {p q z : Pt}
abbrev Vec (r : ℕ) := Reduced (r+1)

def act : Mat r →L[ℝ] Vec r →L[ℝ] Vec r :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap).toContinuousLinearMap

def Piece.field (c : Piece s g p q) (t : ℝ) := act (K s (c.pos t) (c.vel t))

theorem Piece.continuous (c : Piece s g p q) : ContinuousOn c.pos (Icc c.a c.b) :=
  fun t ht => (c.deriv t ht).continuousWithinAt

theorem Piece.field_cont (c : Piece s g p q) : ContinuousOn c.field (Icc c.a c.b) :=
  act.continuous.comp_continuousOn (K_cont c.continuous c.cont c.inside)

/-- Transport is specified by the actual vector ODE on each piece. -/
def Piece.Carries (c : Piece s g p q) (v w : Vec r) :=
  ∃ Y, Y c.a = v ∧ Y c.b = w ∧ Solves c.field (Icc c.a c.b) Y

inductive Chain (s : Spectrum (r+1)) (g : Gap (r+1)) : Pt → Pt → Type
  | piece {p q : Pt} : Piece s g p q → Chain s g p q
  | join {p q z : Pt} : Chain s g p q → Chain s g q z → Chain s g p z

def Carries : {p q : Pt} → Chain s g p q → Vec r → Vec r → Prop
  | _, _, .piece c, v, w => c.Carries v w
  | _, _, .join c d, v, w => ∃ y, Carries c v y ∧ Carries d y w

theorem transport_exists (c : Chain s g p q) (v : Vec r) : ∃ w, Carries c v w := by
  induction c generalizing v with
  | piece c =>
    obtain ⟨Y,e,d,_⟩ := solve c.field_cont (left_mem_Icc.mpr c.le) v
    exact ⟨Y c.b,Y,e,rfl,d⟩
  | join _ _ ih ij =>
    obtain ⟨y,h⟩ := ih v
    obtain ⟨w,k⟩ := ij y
    exact ⟨w,y,h,k⟩

theorem start_mem (c : Chain s g p q) : p ∈ region s g := by
  induction c with
  | piece c => exact c.start ▸ c.inside (left_mem_Icc.mpr c.le)
  | join _ _ ih _ => exact ih

theorem radial_initial (ho : o ∈ region s g) {F} (h : Radial s g o F) : F o 1 = 1 := by
  have sol : Ode (fun _ => 0) (F o) := by simpa [K] using! (h o ho).2
  exact ode_unique continuousOn_const sol (G := fun _ => 1)
    (fun t _ => by simpa using! (hasDerivWithinAt_const t I (1 : Mat r))) (h o ho).1 i1

theorem radial_piece (ho : o ∈ region s g) {F} (h : Radial s g o F)
    (c : Piece s g p q) (v : Vec r) :
    Solves c.field (Icc c.a c.b) (fun t => act (F (c.pos t) 1) v) := by
  intro t ht
  let ev := (ContinuousLinearMap.apply ℝ (Vec r) v).comp (act (r := r))
  have e := ev.hasFDerivAt.comp_hasDerivWithinAt t
    (radial_deriv ho h c.inside c.continuous ht (c.deriv t ht))
  change HasDerivWithinAt _ ((K s (c.pos t) (c.vel t)).mulVec ((F (c.pos t) 1).mulVec v)) _ _
  rw [Matrix.mulVec_mulVec]
  exact e

/-- Backward uniqueness on a chord gives invertibility of the global frame. -/
theorem radial_unit (ho : o ∈ region s g) {F} (h : Radial s g o F)
    (hp : p ∈ region s g) : IsUnit (F p 1) := by
  let c : Piece s g o p := {
    a := 0, b := 1, le := zero_le_one
    pos := line o (p-o), vel := fun _ => p-o
    start := by simp [line]
    finish := chord_end o p
    inside := fun _ ht => chord_mem ho hp ht
    deriv := fun t _ => by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (p-o)).const_add o).hasDerivWithinAt
        (s := I)
    cont := continuousOn_const }
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w e
  have e' : act (F (c.pos c.b) 1) v = act (F (c.pos c.b) 1) w := by
    rw [c.finish]; exact e
  have eq := unique c.field_cont (right_mem_Icc.mpr c.le) (radial_piece ho h c v)
    (radial_piece ho h c w) e' (left_mem_Icc.mpr c.le)
  dsimp only at eq
  rw [c.start,radial_initial ho h] at eq
  change (1 : Mat r).mulVec v = (1 : Mat r).mulVec w at eq
  simpa using! eq

theorem radial_transport (ho : o ∈ region s g) {F} (h : Radial s g o F)
    (c : Chain s g p q) (v w : Vec r) (e : Carries c (act (F p 1) v) w) :
    w = act (F q 1) v := by
  induction c generalizing w with
  | piece c =>
    obtain ⟨Y,ya,yb,dY⟩ := e
    have eq := unique c.field_cont (left_mem_Icc.mpr c.le) dY (radial_piece ho h c v)
      (by rw [ya,c.start]) (right_mem_Icc.mpr c.le)
    simpa only [yb,c.finish] using! eq
  | join _ _ ih ij =>
    obtain ⟨y,hy,hw⟩ := e
    rw [ih y hy] at hw
    exact ij w hw

/-- T2. Any two finite concatenations of C¹ pieces with the same endpoints
give the same final state for every initial reduced vector. -/
theorem path_independent (c d : Chain s g p q) {v w y : Vec r}
    (hc : Carries c v w) (hd : Carries d v y) : w = y := by
  have m := start_mem c
  obtain ⟨F,h⟩ := radial_exists m
  have e : act (F p 1) v = v := by
    rw [radial_initial m h]
    exact Matrix.one_mulVec v
  exact (radial_transport m h c v w (by rwa [e])).trans
    (radial_transport m h d v y (by rwa [e])).symm

end HGM.Transport.Path
