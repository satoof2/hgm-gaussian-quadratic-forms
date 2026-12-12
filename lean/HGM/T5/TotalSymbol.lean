module

public import HGM.T5.PlaneSymbol
public import HGM.T5.DimensionBridge

@[expose] public section
noncomputable section
namespace HGM.T5.TotalSymbol
open Integration GA Symbols WeylAction OrderComparison DifferentialPBW Algebra.Filtration
open scoped RealInnerProductSpace
variable {n : ℕ}
abbrev Alg (n : ℕ) := IntegrationGrowth.A ℂ n
set_option maxHeartbeats 500000

/-- A simultaneous lift of an operator and its degree-k symbol. -/
def Lift (k : ℕ) (P : Op n) (p : Sym n) : Prop :=
  ∃ a : Alg n, a ∈ F _ k ∧ act (total n) a = P ∧
    ∀ z, p z = DimensionBridge.eval z (slice k a)

variable {k l : ℕ} {P Q : Op n} {p q : Sym n}

theorem Lift.add (h : Lift k P p) (g : Lift k Q q) : Lift k (P+Q) (p+q) := by
  obtain ⟨a,ha,rfl,hp⟩ := h
  obtain ⟨b,hb,rfl,hq⟩ := g
  refine ⟨a+b, add_mem ha hb, map_add _ _ _, fun z => ?_⟩
  rw [Pi.add_apply, hp, hq, map_add, map_add]

theorem Lift.mul (h : Lift k P p) (g : Lift l Q q) : Lift (k+l) (P*Q) (p*q) := by
  obtain ⟨a,ha,rfl,hp⟩ := h
  obtain ⟨b,hb,rfl,hq⟩ := g
  refine ⟨a*b, (product_bounds ha hb).1, map_mul _ _ _, fun z => ?_⟩
  rw [Pi.mul_apply, hp, hq, slice_mul ⟨_,ha⟩ ⟨_,hb⟩, map_mul]

theorem lift_X (i : IntegrationGrowth.Idx n) :
    Lift 0 (act (total n) (WeylAlgebra.X ℂ i)) (fun z => DimensionBridge.value z (false,i)) := by
  refine ⟨_, ?_, rfl, fun z => ?_⟩
  · simpa using XMonomial_mem (Finsupp.single i 1)
  · rw [slice_X, DimensionBridge.eval, MvPolynomial.aeval_X]

theorem lift_D (i : IntegrationGrowth.Idx n) :
    Lift 1 (act (total n) (WeylAlgebra.D ℂ i)) (fun z => DimensionBridge.value z (true,i)) := by
  refine ⟨_, D_mem i, rfl, fun z => ?_⟩
  rw [slice_D, DimensionBridge.eval, MvPolynomial.aeval_X]

theorem lift_w (i : Fin n) : Lift 0 (wop i) (fun z => z.1.2 i) := by
  rw [← act_w]
  exact lift_X _

theorem lift_slope (R : Form n) (i : Fin n) :
    Lift 0 (slope R i) (fun z => grad R z.1.2 i) := by
  let c := fun j => (gradForm R (e i) (e j) : ℂ)
  let x := fun j : Fin n => WeylAlgebra.X ℂ (Sum.inr j : IntegrationGrowth.Idx n)
  refine ⟨∑ j, c j • x j, Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_), ?_, ?_⟩
  · simpa [x] using XMonomial_mem (Finsupp.single (Sum.inr j : IntegrationGrowth.Idx n) 1)
  · simp only [map_sum, map_smul, x, act_w, slope_eq, c]
  · intro z
    simp only [map_sum, map_smul, x, slice_X, DimensionBridge.eval, MvPolynomial.aeval_X]
    change grad R z.1.2 i = ∑ j, c j * z.1.2 j
    simp [grad, coeff, c, gradForm, Finset.mul_sum, mul_assoc]

theorem lift_quad (R : Form n) :
    Lift 0 (∑ i, wop i * slope ((1/2:ℝ) • R) i) (fun z => quad R z.1.2) := by
  have h (i : Fin n) := (lift_w i).mul (lift_slope ((1/2:ℝ) • R) i)
  unfold Lift at h
  choose a ha he hp using h
  refine ⟨∑ i, a i, Submodule.sum_mem _ (fun i _ => ha i), by rw [map_sum]; simp_rw [he], ?_⟩
  intro z
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hp i, Pi.mul_apply]
  simp only [grad, coeff, smul_apply, real_inner_smul_right,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Lift.remove {S : Op n} (h : Lift 0 P p) (g : Lift 0 Q q) (e : P = S + Q) :
    Lift 0 S (p-q) := by
  obtain ⟨a,ha,rfl,hp⟩ := h
  obtain ⟨b,hb,rfl,hq⟩ := g
  refine ⟨a-b, sub_mem ha hb, ?_, fun z => ?_⟩
  · have he : act (total n) (a-b) + act (total n) b = S + act (total n) b := by
      rw [← map_add, sub_add_cancel, e]
    apply LinearMap.ext
    intro T
    apply pair_ext
    intro φ
    exact add_right_cancel (show pair (act (total n) (a-b) T) φ + pair (act (total n) b T) φ =
      pair (S T) φ + pair (act (total n) b T) φ from congrArg (fun L : Op n => pair (L T) φ) he)
  · rw [Pi.sub_apply, hp, hq, map_sub, map_sub]

variable {B C : Form n}

theorem order_symbol (h : Order B C k P p) : Lift k P p := by
  induction h with
  | scalar c =>
    have hc := algebraMap_mem_zero (F (IntegrationGrowth.Idx n)) c
    refine ⟨_, hc, AlgHom.commutes _ _, fun z => ?_⟩
    rw [← gr_symbol 0 ⟨_,hc⟩, symbol_algebraMap, AlgEquiv.commutes, AlgHom.commutes]
    rfl
  | x =>
    exact (lift_X (.inl false)).remove (lift_quad B)
      (by rw [act_X]; exact coord_split (B := B) (C := C) (ContinuousLinearMap.fst ℝ ℝ ℝ) B (fun _ => rfl))
  | y =>
    exact (lift_X (.inl true)).remove (lift_quad C)
      (by rw [act_X]; exact coord_split (B := B) (C := C) (ContinuousLinearMap.snd ℝ ℝ ℝ) C (fun _ => rfl))
  | w i => exact lift_w i
  | grad R i => exact lift_slope R i
  | x' => have hd := lift_D (n := n) (.inl false); rw [act_D] at hd; exact hd
  | y' => have hd := lift_D (n := n) (.inl true); rw [act_D] at hd; exact hd
  | w' i => rw [← act_dw]; exact lift_D _
  | up _ ih =>
    obtain ⟨a,ha,rfl,_⟩ := ih
    refine ⟨a, monotone_F (Nat.le_succ _) ha, rfl, fun z => ?_⟩
    rw [slice_promote _ ⟨_,ha⟩, map_zero]
    rfl
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

theorem coord_zero (l : GA.P →L[ℝ] ℝ) (R : Form n)
    (hl : ∀ w, l (forms B C w) = ⟪w,R w⟫)
    (hs : mult (slack_smooth (forms_smooth B C) l) ∈ step B C 0) :
    coord (l.comp (fstL n)) ∈ step B C 0 := by
  rw [coord_split (B := B) (C := C) l R hl]
  exact add_mem hs (Submodule.sum_mem _ fun i _ =>
    ⟨_, (Order.w i).mul (Order.grad ((1/2:ℝ) • R) i)⟩)

theorem represent (B C : Form n) {a : Alg n} (ha : a ∈ F _ k) :
    act (total n) a ∈ step B C k := by
  refine filtered_induction (fun j u => act (total n) u ∈ step B C j) ?_ ?_ ?_ ?_ ?_ ?_ ha
  · intro c
    rw [AlgHom.commutes]
    exact ⟨_,Order.scalar c⟩
  · rintro ((_ | _) | i)
    · rw [act_X]
      exact coord_zero (ContinuousLinearMap.fst ℝ ℝ ℝ) B (fun _ => rfl) ⟨_,Order.x⟩
    · rw [act_X]
      exact coord_zero (ContinuousLinearMap.snd ℝ ℝ ℝ) C (fun _ => rfl) ⟨_,Order.y⟩
    · rw [act_w]; exact ⟨_,Order.w i⟩
  · rintro ((_ | _) | i)
    · rw [act_D]; exact ⟨_,Order.x'⟩
    · rw [act_D]; exact ⟨_,Order.y'⟩
    · rw [act_dw]; exact ⟨_,Order.w' i⟩
  · rintro j u ⟨_,h⟩
    exact ⟨_,h.up⟩
  · intro j u v h g
    rw [map_add]
    exact add_mem h g
  · intro i j u v h g
    rw [map_mul]
    exact filtration_mul B C h g

theorem mem_iff_order (B C : Form n) (k : ℕ) (a : Alg n) :
    a ∈ F _ k ↔ ∃ p, Order B C k (totalEquiv B C a).val p := by
  refine ⟨represent B C, ?_⟩
  rintro ⟨p,h⟩
  obtain ⟨b,hb,e,_⟩ := order_symbol h
  exact (show b = a from total_faithful n e) ▸ hb

theorem order_gr {u : F (IntegrationGrowth.Idx n) k}
    (h : Order B C k (totalEquiv B C u.val).val p) (z : Phase n) :
    p z = DimensionBridge.eval z (grEquiv (symbol _ k u)) := by
  obtain ⟨b,_,e,g⟩ := order_symbol h
  rw [gr_symbol, g, show b = u.val from total_faithful n e]

theorem unique (h : Order B C k P p) (g : Order B C k P q) : p = q := by
  obtain ⟨a,_,e,hp⟩ := order_symbol h
  obtain ⟨b,_,f,hq⟩ := order_symbol g
  funext z
  rw [hp, hq, total_faithful n (e.trans f.symm)]

end HGM.T5.TotalSymbol
