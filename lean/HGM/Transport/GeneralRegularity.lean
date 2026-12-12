module

public import HGM.Transport.Path
public import HGM.Transport.Reduction

@[expose] public section
noncomputable section
namespace HGM.Transport
open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

/-- Absorb the maximum on a short vertical interval into the initial value. -/
private theorem short_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f d : ℝ → E} {y b K : ℝ} (hk : 0 ≤ K) (small : K * dist b y < 1/2)
    (h : ∀ t ∈ closedBall y (dist b y), HasDerivAt f (d t) t ∧ ‖d t‖ ≤ K * ‖f t‖) :
    dist (f b) (f y) ≤ K * (2 * ‖f y‖) * dist b y := by
  have hy : y ∈ closedBall y (dist b y) := mem_closedBall_self dist_nonneg
  have hc : ContinuousOn f (closedBall y (dist b y)) :=
    fun t ht => (h t ht).1.continuousAt.continuousWithinAt
  obtain ⟨m,hm,hmx⟩ := (isCompact_closedBall y (dist b y)).exists_isMaxOn ⟨y,hy⟩ hc.norm
  have est : ∀ t ∈ closedBall y (dist b y), ‖f t - f y‖ ≤ K * ‖f m‖ * dist b y := by
    intro t ht
    refine ((convex_closedBall y (dist b y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := d) (fun u hu => (h u hu).1.hasDerivWithinAt)
      (fun u hu => (h u hu).2.trans (mul_le_mul_of_nonneg_left (hmx hu) hk)) hy ht).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp ht) (by positivity)
  have M : ‖f m‖ ≤ 2 * ‖f y‖ := by
    nlinarith [norm_sub_norm_le (f m) (f y), est m hm,
      mul_le_mul_of_nonneg_right small.le (norm_nonneg (f m))]
  rw [dist_eq_norm]
  exact (est b (mem_closedBall.mpr le_rfl)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left M hk) dist_nonneg)

variable {r : ℕ} {s : Spectrum (r+1)} {g : Gap (r+1)}
  {W : ℝ → ℝ → Reduced (r+1)}

private theorem coeff_cont (s : Spectrum (r+1)) (g : Gap (r+1)) (a : Axis) :
    ContinuousOn (fun p => Path.act (Path.coeff s a p)) (region s g) := by
  obtain ⟨_,_,h⟩ := Path.coeff_factors s g a
  exact Path.act.continuous.comp_continuousOn h.1

theorem reduced_continuous
    (sys : ∀ x y, (x,y) ∈ region s g → ReducedSystem s x y W) :
    ContinuousOn (Function.uncurry W) (region s g) := by
  rintro ⟨x,y⟩ hp
  apply ContinuousAt.continuousWithinAt
  let A := fun p => Path.act (Path.coeff s .y p)
  let K := ‖A (x,y)‖ + 1
  have hk : 0 ≤ K := by unfold K; positivity
  have ca : ContinuousAt A (x,y) :=
    (coeff_cont s g .y).continuousAt ((region_open s g).mem_nhds hp)
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (((region_open s g).eventually_mem hp).and
    (ca.norm.eventually (gt_mem_nhds (show ‖A (x,y)‖ < K by unfold K; linarith))))
  have dx : HasDerivAt (fun a => W a y) ((systemMatrix x y s .x).mulVec (W x y)) x :=
    hasDerivAt_pi.mpr (sys x y hp .x)
  have cx : ContinuousAt (fun p : ℝ × ℝ => W p.1 y) (x,y) :=
    dx.continuousAt.comp (f := Prod.fst) (x := (x,y)) continuousAt_fst
  have cy : ContinuousAt (fun p : ℝ × ℝ => K * dist p.2 y) (x,y) := by fun_prop
  have cb : ContinuousAt (fun p : ℝ × ℝ =>
      K * (2 * ‖W p.1 y‖) * dist p.2 y + dist (W p.1 y) (W x y)) (x,y) :=
    ((continuousAt_const.mul (continuousAt_const.mul cx.norm)).mul
      (continuousAt_snd.dist continuousAt_const)).add (cx.dist continuousAt_const)
  rw [Metric.continuousAt_iff']
  intro ε he
  filter_upwards [ball_mem_nhds (x,y) hδ,
    cy.eventually (gt_mem_nhds (show K * dist (x,y).2 y < 1/2 by simp)),
    cb.eventually (gt_mem_nhds (show K * (2 * ‖W (x,y).1 y‖) * dist (x,y).2 y +
      dist (W (x,y).1 y) (W x y) < ε by simpa using he))] with p h small bound
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at h
  refine lt_of_le_of_lt ((dist_triangle _ (W p.1 y) _).trans (add_le_add_left
    (short_bound (f := W p.1) (d := fun t => A (p.1,t) (W p.1 t)) hk small ?_) _)) bound
  intro t ht
  have hpt := H (y := (p.1,t)) (by
    rw [Prod.dist_eq]; exact max_lt h.1 ((mem_closedBall.mp ht).trans_lt h.2))
  exact ⟨hasDerivAt_pi.mpr (sys _ _ hpt.1 .y), ((A (p.1,t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hpt.2) (norm_nonneg _))⟩

theorem reduced_differentiable
    (sys : ∀ x y, (x,y) ∈ region s g → ReducedSystem s x y W)
    {x y : ℝ} (hp : (x,y) ∈ region s g) (i : ReducedIndex (r+1)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => W p.1 p.2 i) (x,y) := by
  let rhs := fun a x y => (systemMatrix x y s a).mulVec (W x y) i
  have h (a : Axis) : ContinuousOn (Function.uncurry (rhs a)) (region s g) :=
    (continuous_apply i).comp_continuousOn
      ((coeff_cont s g a).clm_apply (reduced_continuous sys))
  exact joint (region_open s g) hp (f := fun t u => W t u i) (u := rhs .x) (v := rhs .y)
    (fun t u p => sys t u p .x i) (fun t u p => sys t u p .y i) (h .x) (h .y)

/-- Corollary 2 for a solution on the entire sector, including the restored entry. -/
theorem transport_M_general {x x₀ c : ℝ} (lo : s.lam g.left < c) (hi : c < s.lam g.right)
    (sys : ∀ t u, (t,u) ∈ region s g → ReducedSystem s t u W)
    (hx : 0 < x) (h₀ : 0 < x₀) (i : Fin (r+1)) :
    restore s x (c*x) (W x (c*x)) (.M i) =
      L s x x₀ * restore s x₀ (c*x₀) (W x₀ (c*x₀)) (.M i) := by
  have ray (t : ℝ) (ht : 0 < t) : (t,c*t) ∈ region s g :=
    ⟨ht, mul_lt_mul_of_pos_right lo ht, mul_lt_mul_of_pos_right hi ht⟩
  exact transport_M lo hi (fun t ht => sys _ _ (ray t ht))
    (fun t ht j => reduced_differentiable sys (ray t ht) (.M j)) hx h₀ i

end HGM.Transport
