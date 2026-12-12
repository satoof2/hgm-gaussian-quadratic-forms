module
public import HGM.Transport.GeneralRadial
public import HGM.Transport.FiniteSpan
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
namespace HGM.Transport.Formal
open General P1 Flat MvPolynomial
set_option maxHeartbeats 1000000

abbrev K := FractionRing Poly
abbrev ι := algebraMap Poly K
def val (x y : ℝ) := eval (![x,y] : Fin 2 → ℝ)
def coord (b : Bool) : Fin 2 := if b then 1 else 0

theorem rename_eval (x y : ℝ) (n : FiniteSpan.R) :
    val x y (rename coord n) = FiniteSpan.ev n (x,y) := by
  induction n using MvPolynomial.induction_on with
  | C c => simp [val, FiniteSpan.ev]
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, Pi.mul_apply]
    cases i <;> simp [val, coord, FiniteSpan.ev]

variable {r : ℕ} {s : Spectrum (r+1)} (p : Ray s)
abbrev I (r : ℕ) := ReducedIndex (r+1)

def Rep (w : K) (f : Field2) : Prop :=
  ∃ n d : Poly, w = ι n / ι d ∧ ∀ x y, (x,y) ∈ region s p.gap →
    val x y d ≠ 0 ∧ f x y = val x y n / val x y d

theorem presentation (a : Axis) (i j : I r) :
    ∃ w, Rep p w (fun x y => systemMatrix x y s a i j) := by
  obtain ⟨n,d,h⟩ := FiniteSpan.quotient (matrix_rational s p.gap a i j)
  refine ⟨_, rename coord n, rename coord d, rfl, fun x y hx => ?_⟩
  simp only [rename_eval]
  exact h (x,y) hx

def A (a : Axis) : Matrix (I r) (I r) K :=
  Matrix.of fun i j => (presentation p a i j).choose

theorem regular (a : Axis) (i j : I r) :
    Rep p (A p a i j) (fun x y => systemMatrix x y s a i j) :=
  (presentation p a i j).choose_spec

theorem nonzero {d : Poly}
    (h : ∀ x y, (x,y) ∈ region s p.gap → val x y d ≠ 0) : ι d ≠ 0 := by
  intro e
  have E : d = 0 := IsFractionRing.injective Poly K (e.trans (map_zero ι).symm)
  exact h _ _ (ray_mem p p.start_pos) (by rw [E, map_zero])

def axis : Axis → Fin 2 | .x => 0 | .y => 1
def num (a : Axis) (n d : Poly) :=
  pderiv (axis a) n * d - n * pderiv (axis a) d

theorem fractions (w : K) : ∃ n d : Poly, ι d ≠ 0 ∧ ι n / ι d = w := by
  obtain ⟨n,d,h,e⟩ := IsFractionRing.div_surjective Poly w
  exact ⟨n,d,fun z => (mem_nonZeroDivisors_iff_ne_zero.mp h)
    (IsFractionRing.injective Poly K (z.trans (map_zero ι).symm)),e⟩

def diff (a : Axis) (w : K) : K :=
  let n := (fractions w).choose
  let d := (fractions w).choose_spec.choose
  ι (num a n d) / ι (d^2)

theorem diff_div (a : Axis) (u v : Poly) (hv : ι v ≠ 0) :
    diff a (ι u / ι v) = ι (num a u v) / ι (v^2) := by
  let w := ι u / ι v
  let n := (fractions w).choose
  let d := (fractions w).choose_spec.choose
  have hd : ι d ≠ 0 := (fractions w).choose_spec.choose_spec.1
  have eq : ι n / ι d = ι u / ι v := (fractions w).choose_spec.choose_spec.2
  have E : n*v = u*d := IsFractionRing.injective Poly K (by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hd hv).mp eq)
  have F := congrArg (pderiv (axis a) (R := ℝ)) E
  rw [pderiv_mul, pderiv_mul] at F
  change ι (num a n d) / ι (d^2) = _
  apply (div_eq_div_iff (by rw [map_pow]; exact pow_ne_zero _ hd)
    (by rw [map_pow]; exact pow_ne_zero _ hv)).mpr
  rw [← map_mul, ← map_mul]
  apply congrArg ι
  unfold num
  linear_combination d*v*F - (d*pderiv (axis a) v + v*pderiv (axis a) d)*E

theorem poly_deriv (a : Axis) (x y : ℝ) (n : Poly) :
    HasDerivAt (a.slice x y (fun t u => val t u n))
      (val x y (pderiv (axis a) n)) (a.atPoint x y) := by
  have Xd (i : Fin 2) : HasDerivAt (a.slice x y (fun t u => val t u (X i)))
      (val x y (pderiv (axis a) (X i))) (a.atPoint x y) := by
    cases a <;> fin_cases i <;>
      simp [Axis.slice, Axis.atPoint, val, axis, pderiv_X] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  induction n using MvPolynomial.induction_on with
  | C c => cases a <;> simp [Axis.slice, val] <;> exact hasDerivAt_const _ _
  | add n m h k =>
    simp only [map_add]
    cases a <;> exact h.add k
  | mul_X n i h =>
    simp only [pderiv_mul, map_add, map_mul]
    cases a <;> exact h.mul (Xd i)

variable {p} {w z : K} {f g : Field2}

theorem Rep.deriv (h : Rep p w f) (a : Axis) (hg : FiniteSpan.Diff (region s p.gap) a f g) :
    Rep p (diff a w) g := by
  obtain ⟨n,d,rfl,H⟩ := h
  rw [diff_div a n d (nonzero p (fun x y hx => (H x y hx).1))]
  refine ⟨_,_,rfl, fun x y hx => ?_⟩
  have hd := (H x y hx).1
  simp only [num, map_sub, map_mul, map_pow]
  refine ⟨pow_ne_zero _ hd, (hg x y hx).unique ?_⟩
  have e := (region_open s p.gap).mem_nhds hx
  cases a
  · apply ((poly_deriv .x x y n).div (poly_deriv .x x y d) hd).congr_of_eventuallyEq
    filter_upwards [(show Filter.Tendsto (fun t => (t,y)) (nhds x) (nhds (x,y)) from continuousAt_id.prodMk continuousAt_const) e] with t ht
    exact (H t y ht).2
  · apply ((poly_deriv .y x y n).div (poly_deriv .y x y d) hd).congr_of_eventuallyEq
    filter_upwards [(show Filter.Tendsto (fun t => (x,t)) (nhds y) (nhds (x,y)) from continuousAt_const.prodMk continuousAt_id) e] with t ht
    exact (H x t ht).2

theorem partial_regular (p : Ray s) (a b : Axis) (i j : I r) :
    Rep p (diff b (A p a i j)) (fun x y => partialMatrix s x y a b i j) :=
  (regular p a i j).deriv b (fun _ _ hx => entry_deriv hx a b i j)

theorem Rep.add (h : Rep p w f) (k : Rep p z g) :
    Rep p (w + z) (fun x y => f x y + g x y) := by
  obtain ⟨n,d,rfl,H⟩ := h
  obtain ⟨u,v,rfl,J⟩ := k
  refine ⟨n*v + u*d,d*v,?_, fun x y hx => ?_⟩
  · have hd := nonzero p (fun x y hx => (H x y hx).1)
    have hv := nonzero p (fun x y hx => (J x y hx).1)
    simp only [map_mul, map_add]
    field_simp
  · obtain ⟨hd,e⟩ := H x y hx
    obtain ⟨hv,b⟩ := J x y hx
    rw [map_mul]
    refine ⟨mul_ne_zero hd hv, ?_⟩
    simp only [e, b, map_mul, map_add]
    field_simp

theorem Rep.sub (h : Rep p w f) (k : Rep p z g) :
    Rep p (w - z) (fun x y => f x y - g x y) := by
  obtain ⟨n,d,rfl,H⟩ := h
  obtain ⟨u,v,rfl,J⟩ := k
  refine ⟨n*v - u*d,d*v,?_, fun x y hx => ?_⟩
  · have hd := nonzero p (fun x y hx => (H x y hx).1)
    have hv := nonzero p (fun x y hx => (J x y hx).1)
    simp only [map_mul, map_sub]
    field_simp
  · obtain ⟨hd,e⟩ := H x y hx
    obtain ⟨hv,b⟩ := J x y hx
    rw [map_mul]
    refine ⟨mul_ne_zero hd hv, ?_⟩
    simp only [e, b, map_mul, map_sub]
    field_simp

theorem Rep.mul (h : Rep p w f) (k : Rep p z g) :
    Rep p (w * z) (fun x y => f x y * g x y) := by
  obtain ⟨n,d,rfl,H⟩ := h
  obtain ⟨u,v,rfl,J⟩ := k
  refine ⟨n*u,d*v,?_, fun x y hx => ?_⟩
  · have hd := nonzero p (fun x y hx => (H x y hx).1)
    have hv := nonzero p (fun x y hx => (J x y hx).1)
    simp only [map_mul]
    field_simp
  · obtain ⟨hd,e⟩ := H x y hx
    obtain ⟨hv,b⟩ := J x y hx
    rw [map_mul]
    refine ⟨mul_ne_zero hd hv, ?_⟩
    simp only [e, b, map_mul]
    field_simp

theorem Rep.sum {α : Type} (t : Finset α) (u : α → K) (F : α → Field2)
    (h : ∀ i, Rep p (u i) (F i)) :
    Rep p (∑ i ∈ t, u i) (fun x y => ∑ i ∈ t, F i x y) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,1,by simp, fun _ _ _ => by simp⟩
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

variable (p)
theorem product (a b : Axis) (i j : I r) :
    Rep p ((A p a * A p b) i j)
      (fun x y => (systemMatrix x y s a * systemMatrix x y s b) i j) := by
  simp only [Matrix.mul_apply]
  exact Rep.sum _ _ (fun k x y => systemMatrix x y s a i k * systemMatrix x y s b k j)
    (fun k => (regular p a i k).mul (regular p b k j))

def curvature :=
  (A p .x).map (diff .y) - (A p .y).map (diff .x) +
    A p .x * A p .y - A p .y * A p .x

theorem curvature_regular (i j : I r) :
    Rep p (curvature p i j) (fun x y =>
      (partialMatrix s x y .x .y - partialMatrix s x y .y .x +
        P x y s * Q x y s - Q x y s * P x y s) i j) :=
  (((partial_regular p .x .y i j).sub (partial_regular p .y .x i j)).add
    (product p .x .y i j)).sub (product p .y .x i j)

theorem curvature_zero : curvature p = 0 := by
  ext i j
  obtain ⟨n,d,e,h⟩ := curvature_regular p i j
  have hn : n = 0 := numerator_zero p n d i j (by
    intro u hu
    obtain ⟨hd,hf⟩ := h _ _ hu
    have U : ![u 0,u 1] = u := by funext k; fin_cases k <;> rfl
    unfold val at hd hf
    rw [U] at hd hf
    exact ((eq_div_iff hd).mp hf).symm.trans (mul_comm _ _))
  rw [e, hn, map_zero, zero_div, Matrix.zero_apply]

end HGM.Transport.Formal
