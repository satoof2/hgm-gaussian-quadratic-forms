module

public import HGM.Closure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open scoped TensorProduct Topology
namespace HGM.Transport.FiniteSpan
open Filter
variable {D : Set (ℝ × ℝ)} {f g : Field2}

def Diff (D : Set (ℝ × ℝ)) (a : Axis) (f g : Field2) :=
  ∀ x y, (x,y) ∈ D → HasDerivAt (a.slice x y f) (g x y) (a.atPoint x y)

theorem ratAdd (hf : RationalOn D f) (hg : RationalOn D g) :
    RationalOn D (fun x y => f x y + g x y) := by
  simpa using hf.sub ((RationalOn.const 0).sub hg)

theorem ratSum {ι : Type} (s : Finset ι) (u : ι → Field2) (h : ∀ i, RationalOn D (u i)) :
    RationalOn D (fun x y => ∑ i ∈ s, u i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RationalOn.const (D := D) 0)
  | @insert i s hi ih => simpa [hi] using ratAdd (h i) ih

theorem rational_diff (a : Axis) (hf : RationalOn D f) :
    ∃ g, RationalOn D g ∧ Diff D a f g := by
  induction hf with
  | const c => exact ⟨_, .const 0, fun x y _ => by cases a <;> exact hasDerivAt_const _ _⟩
  | X =>
    cases a
    · exact ⟨_, .const 1, fun x _ _ => hasDerivAt_id' x⟩
    · exact ⟨_, .const 0, fun x y _ => hasDerivAt_const y x⟩
  | Y =>
    cases a
    · exact ⟨_, .const 0, fun x y _ => hasDerivAt_const x y⟩
    · exact ⟨_, .const 1, fun _ y _ => hasDerivAt_id' y⟩
  | sub _ _ ih ij =>
    obtain ⟨_, u, du⟩ := ih
    obtain ⟨_, v, dv⟩ := ij
    exact ⟨_, u.sub v, fun x y p => by cases a <;> exact (du x y p).sub (dv x y p)⟩
  | mul h k ih ij =>
    obtain ⟨_, u, du⟩ := ih
    obtain ⟨_, v, dv⟩ := ij
    exact ⟨_, ratAdd (u.mul k) (h.mul v), fun x y p => by
      cases a <;> exact (du x y p).mul (dv x y p)⟩
  | div h k nz ih ij =>
    obtain ⟨_, u, du⟩ := ih
    obtain ⟨_, v, dv⟩ := ij
    refine ⟨_, ((u.mul k).sub (h.mul v)).div (k.mul k)
      (fun _ _ p => mul_ne_zero (nz p) (nz p)), fun x y p => ?_⟩
    cases a <;> simp only [← sq] <;> exact (du x y p).div (dv x y p) (nz p)
  | sum _ ih =>
    choose u hu du using ih
    refine ⟨_, .sum hu, fun x y p => ?_⟩
    cases a <;> exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => du i x y p)

variable {r : ℕ} {s : Spectrum (r+1)} {gap : Gap (r+1)}
abbrev Idx (r : ℕ) := ReducedIndex (r+1)
variable {W : ℝ → ℝ → Reduced (r+1)}

def Comb (D : Set (ℝ × ℝ)) (W : ℝ → ℝ → Reduced (r+1)) (f : Field2) :=
  ∃ c : Idx r → Field2, (∀ i, RationalOn D (c i)) ∧
    ∀ x y, (x,y) ∈ D → f x y = ∑ i, c i x y * W x y i

def iter (f : Field2) : List Axis → Field2
  | [] => f
  | a :: l => fun x y => deriv (a.slice x y (iter f l)) (a.atPoint x y)


theorem differentiate_comb (sys : ∀ x y, (x,y) ∈ region s gap → ReducedSystem s x y W)
    (a : Axis) (ih : Comb (region s gap) W f) :
    ∃ g, Comb (region s gap) W g ∧ Diff (region s gap) a f g := by
    classical
    obtain ⟨c, hc, eq⟩ := ih
    choose d hd dd using fun i => rational_diff a (hc i)
    let m := fun i j x y => systemMatrix x y s a i j
    refine ⟨fun x y => ∑ j, (d j x y + ∑ i, c i x y * m i j x y) * W x y j,
      ⟨fun j x y => d j x y + ∑ i, c i x y * m i j x y,
      fun j => ratAdd (hd j) (ratSum Finset.univ (fun i x y => c i x y * m i j x y)
        (fun i => (hc i).mul (matrix_rational s gap a i j))), fun _ _ _ => rfl⟩, ?_⟩
    intro x y p
    have term (i : Idx r) :
        HasDerivAt (a.slice x y (fun t u => c i t u * W t u i))
          (d i x y * W x y i + c i x y * ∑ j, m i j x y * W x y j) (a.atPoint x y) := by
      have dw := sys x y p a i
      cases a <;> exact (dd i x y p).mul dw
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => term i)
    have e : a.slice x y f =ᶠ[𝓝 (a.atPoint x y)]
        fun t => ∑ i, a.slice x y (fun v u => c i v u * W v u i) t := by
      cases a
      · have ev : ∀ᶠ t in 𝓝 x, (t,y) ∈ region s gap :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually
            ((region_open s gap).eventually_mem p)
        exact ev.mono fun t ht => eq t y ht
      · have ev : ∀ᶠ t in 𝓝 y, (x,t) ∈ region s gap :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually
            ((region_open s gap).eventually_mem p)
        exact ev.mono fun t ht => eq x t ht
    convert h.congr_of_eventuallyEq e using 1
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact congrArg (_ + ·) Finset.sum_comm

theorem all_partials (sys : ∀ x y, (x,y) ∈ region s gap → ReducedSystem s x y W)
    (l : List Axis) : Comb (region s gap) W (iter (fun x y => W x y .F) l) := by
  classical
  induction l with
  | nil =>
    refine ⟨fun i _ _ => if i = .F then 1 else 0, fun _ => .const _, ?_⟩
    intros
    simp [iter]
  | cons a l ih =>
    obtain ⟨g,hg,dg⟩ := differentiate_comb sys a ih
    obtain ⟨c,hc,e⟩ := hg
    exact ⟨c,hc,fun x y p => (dg x y p).deriv.trans (e x y p)⟩

theorem iter_diff (sys : ∀ x y, (x,y) ∈ region s gap → ReducedSystem s x y W)
    (a : Axis) (l : List Axis) :
    Diff (region s gap) a (iter (fun x y => W x y .F) l)
      (iter (fun x y => W x y .F) (a :: l)) := by
  obtain ⟨g,_,dg⟩ := differentiate_comb sys a (all_partials sys l)
  intro x y p
  simp only [iter, (dg x y p).deriv]
  exact dg x y p

abbrev R := MvPolynomial Bool ℝ
abbrev K := FractionRing R
abbrev Plane := ℝ × ℝ
def ev : R →ₐ[ℝ] (Plane → ℝ) :=
  MvPolynomial.aeval (fun i : Bool => if i then Prod.snd else Prod.fst)

def QuotientOn (D : Set Plane) (f : Field2) :=
  ∃ p q : R, ∀ z ∈ D, ev q z ≠ 0 ∧ f z.1 z.2 = ev p z / ev q z

theorem quotient_const (c : ℝ) : QuotientOn D (fun _ _ => c) := by
  refine ⟨MvPolynomial.C c, 1, fun z _ => ?_⟩
  simp [ev]

theorem quotient_add (h : QuotientOn D f) (k : QuotientOn D g) :
    QuotientOn D (fun x y => f x y + g x y) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨p*v+u*q,q*v, fun z hz => ?_⟩
  obtain ⟨a,b⟩ := h z hz
  obtain ⟨c,d⟩ := k z hz
  simp only [map_mul, map_add, Pi.mul_apply, Pi.add_apply, b, d]
  exact ⟨mul_ne_zero a c, by field_simp⟩

theorem quotient (h : RationalOn D f) : QuotientOn D f := by
  classical
  induction h with
  | const c => exact quotient_const c
  | X => exact ⟨MvPolynomial.X false, 1, fun z _ => by simp [ev]⟩
  | Y => exact ⟨MvPolynomial.X true, 1, fun z _ => by simp [ev]⟩
  | sum h ih =>
    generalize (Finset.univ : Finset (Fin _)) = t
    induction t using Finset.induction_on with
    | empty => simpa using (quotient_const (D := D) 0)
    | @insert i t hi ht => simpa [hi] using quotient_add (ih i) ht
  | sub _ _ ih ij =>
    obtain ⟨p,q,h⟩ := ih
    obtain ⟨u,v,k⟩ := ij
    refine ⟨p*v-u*q,q*v, fun z hz => ?_⟩
    obtain ⟨a,b⟩ := h z hz
    obtain ⟨c,d⟩ := k z hz
    simp only [map_mul, map_sub, Pi.mul_apply, Pi.sub_apply, b, d]
    exact ⟨mul_ne_zero a c, by field_simp⟩
  | mul _ _ ih ij =>
    obtain ⟨p,q,h⟩ := ih
    obtain ⟨u,v,k⟩ := ij
    refine ⟨p*u,q*v, fun z hz => ?_⟩
    simp only [map_mul, Pi.mul_apply, (h z hz).2, (k z hz).2]
    exact ⟨mul_ne_zero (h z hz).1 (k z hz).1, div_mul_div_comm _ _ _ _⟩
  | div _ _ nz ih ij =>
    obtain ⟨p,q,h⟩ := ih
    obtain ⟨u,v,k⟩ := ij
    refine ⟨p*v,q*u, fun z hz => ?_⟩
    have n := nz hz
    rw [(k z hz).2] at n
    simp only [map_mul, Pi.mul_apply, (h z hz).2, (k z hz).2]
    exact ⟨mul_ne_zero (h z hz).1 (left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using n :
      ev u z * (ev v z)⁻¹ ≠ 0)), by rw [div_eq_mul_inv (_ / _) (_ / _), inv_div, div_mul_div_comm]⟩

variable (z : Plane)
abbrev V := Germ (𝓝 z) ℝ
def germ : (Plane → ℝ) →+* V z := Germ.coeRingHom (𝓝 z)
scoped instance : Module R (V z) := Module.compHom (V z) ((germ z).comp ev.toRingHom)
abbrev L := K ⊗[R] V z
def loc : V z →ₗ[R] L z := TensorProduct.mk R K (V z) 1
def atGerm (f : Field2) := loc z (germ z (Function.uncurry f))

theorem loc_mul (p : R) (u : Plane → ℝ) :
    loc z (germ z (ev p * u)) = algebraMap R K p • loc z (germ z u) := by
  rw [map_mul]
  change (1 : K) ⊗ₜ[R] (p • germ z u) = algebraMap R K p • ((1 : K) ⊗ₜ[R] germ z u)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  exact congrArg (fun a : K => a ⊗ₜ[R] germ z u) (Algebra.smul_def p (1 : K))

theorem coeff (o : IsOpen D) (hz : z ∈ D) (h : RationalOn D f) (u : Plane → ℝ) :
    ∃ a : K, loc z (germ z (Function.uncurry f * u)) = a • loc z (germ z u) := by
  obtain ⟨p,q,hq⟩ := quotient h
  have nq : q ≠ 0 := by
    intro e
    exact (hq z hz).1 (by simp [e])
  have n := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr nq
  have eq : germ z (ev q * (Function.uncurry f * u)) = germ z (ev p * u) := by
    apply Germ.coe_eq.mpr
    filter_upwards [o.eventually_mem hz] with w hw
    change ev q w * (f w.1 w.2 * u w) = ev p w * u w
    rw [(hq w hw).2, ← mul_assoc, mul_div_cancel₀ _ (hq w hw).1]
  have e := congrArg (loc z) eq
  rw [loc_mul, loc_mul] at e
  exact ⟨_, (inv_smul_smul₀ n _).symm.trans ((congrArg (fun v : L z => (algebraMap R K q)⁻¹ • v) e).trans
    (mul_smul _ _ _).symm)⟩

def states (W : ℝ → ℝ → Reduced (r+1)) :=
  Submodule.span K (Set.range (fun i => atGerm z (fun x y => W x y i)))
def derivatives (f : Field2) :=
  Submodule.span K (Set.range (fun l => atGerm z (iter f l)))

theorem span_le (hz : z ∈ region s gap)
    (sys : ∀ x y, (x,y) ∈ region s gap → ReducedSystem s x y W) :
    derivatives z (fun x y => W x y .F) ≤ states z W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  obtain ⟨c,hc,eq⟩ := all_partials sys l
  let u := fun i (w : Plane) => W w.1 w.2 i
  have e : germ z (Function.uncurry (iter (fun x y => W x y .F) l)) =
      germ z (∑ i, Function.uncurry (c i) * u i) := by
    apply Germ.coe_eq.mpr
    filter_upwards [(region_open s gap).eventually_mem hz] with w hw
    rw [Finset.sum_apply]
    exact eq _ _ hw
  simp only [atGerm]
  rw [e, map_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a,ha⟩ := coeff z (region_open s gap) hz (hc i) (u i)
  rw [ha]
  exact (states z W).smul_mem a (Submodule.subset_span (Set.mem_range_self i))

theorem normal_bound (hz : z ∈ region s gap)
    (b : OrthonormalBasis (Normal.Index s) ℝ (Normal.Space s)) :
    Module.Finite K ↥(derivatives z (Normal.moments s b).F) ∧
    Module.finrank K ↥(derivatives z (Normal.moments s b).F) ≤ 3 * (r+1) := by
  let U := fun x y => reduce ((Normal.moments s b).state x y)
  have le : derivatives z (Normal.moments s b).F ≤ states z U :=
    span_le z hz (W := U) (fun _ _ p => Normal.normal_reduced b p)
  let : Module.Finite K ↥(states z U) := Module.Finite.span_of_finite K (Set.finite_range _)
  let : AddCommGroup (L z) := Module.addCommMonoidToAddCommGroup K (M := _)
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le),
    (Submodule.finrank_mono le).trans
      ((finrank_range_le_card (R := K) (fun i => atGerm z (fun x y => U x y i))).trans_eq
        (reduced_card s))⟩

end HGM.Transport.FiniteSpan
