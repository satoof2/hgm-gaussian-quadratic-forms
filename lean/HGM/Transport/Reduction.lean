module

public import HGM.Closure
public import HGM.P1.Radial
public import HGM.Transport.RadialT

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
namespace HGM.Transport
open Filter Topology P1 Normal

private lemma error_bound {f d : ℝ → ℝ} {a b δ ε D : ℝ} (hδ : 0 < δ)
    (hb : dist b a < δ) (hd : ∀ t, dist t a < δ → HasDerivAt f (d t) t ∧
      ‖d t - D‖ ≤ ε) :
    ‖f b - f a - D * (b-a)‖ ≤ ε * ‖b-a‖ := by
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - D * t) (f' := fun t => d t - D)
    (fun t ht => by
      simpa using! ((hd t ht).1.sub ((hasDerivAt_id' t).const_mul D)).hasDerivWithinAt
        (s := Metric.ball a δ))
    (fun t ht => (hd t ht).2) (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr hb)
  rwa [show f b - f a - D * (b-a) = (f b - D*b) - (f a - D*a) by ring]

/-- Estimate the linearization error on the two sides of a small rectangle. -/
theorem joint {U : Set (ℝ × ℝ)} (ho : IsOpen U) {x y : ℝ} (hp : (x,y) ∈ U)
    {f u v : ℝ → ℝ → ℝ}
    (du : ∀ a b, (a,b) ∈ U → HasDerivAt (fun t => f t b) (u a b) a)
    (dv : ∀ a b, (a,b) ∈ U → HasDerivAt (f a) (v a b) b)
    (cu : ContinuousOn (Function.uncurry u) U) (cv : ContinuousOn (Function.uncurry v) U) :
    DifferentiableAt ℝ (Function.uncurry f) (x,y) := by
  refine ⟨u x y • ContinuousLinearMap.fst ℝ ℝ ℝ + v x y • ContinuousLinearMap.snd ℝ ℝ ℝ,
    hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε he
  have half := half_pos he
  have hU := ho.mem_nhds hp
  have near := (ho.eventually_mem hp).and
    (((cu.continuousAt hU).eventually (Metric.ball_mem_nhds _ half)).and
     ((cv.continuousAt hU).eventually (Metric.ball_mem_nhds _ half)))
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp near
  simp only [dist_eq_norm, Function.uncurry] at H
  refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
  rintro ⟨a,b⟩ hab
  rw [Prod.dist_eq, max_lt_iff] at hab
  have hx := error_bound (f := fun t => f t y) (d := fun t => u t y) (D := u x y) (ε := ε/2)
    hδ hab.1 (fun t ht => by
      have h := H (y := (t,y)) (by rw [Prod.norm_def]; simpa [dist_eq_norm, hδ] using! ht)
      exact ⟨du t y h.1, h.2.1.le⟩)
  have hy := error_bound (f := f a) (d := v a) (D := v x y) (ε := ε/2)
    hδ hab.2 (fun t ht => by
      have h := H (y := (a,t)) (by
        rw [← dist_eq_norm, Prod.dist_eq]
        exact max_lt hab.1 ht)
      exact ⟨dv a t h.1, h.2.2.le⟩)
  change ‖f a b - f x y - (u x y * (a-x) + v x y * (b-y))‖ ≤ ε * ‖(a-x,b-y)‖
  rw [Prod.norm_def, show f a b - f x y - (u x y * (a-x) + v x y * (b-y)) =
    (f a y - f x y - u x y * (a-x)) + (f a b - f a y - v x y * (b-y)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  calc
    _ ≤ ε/2 * max ‖a-x‖ ‖b-y‖ + ε/2 * max ‖a-x‖ ‖b-y‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) half.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) half.le)
    _ = _ := by ring

variable {r : ℕ} {s : Spectrum (r+1)} (p : Ray s)
  (b : OrthonormalBasis (Index s) ℝ (Space s)) {x x₀ : ℝ}

local notation "m" => (moments s b)

theorem normal_radial_data : RadialData p m where
  partials := partials_on b p.gap
  ibp := ibp_on b p.gap
  fy := fun ⦃_ _⦄ h => (weights h (partials_on b p.gap)).Fy
  joint := by
    intro i x y h
    exact joint (region_open s p.gap) h (u := (m).M i) (v := dy ((m).S i))
      (fun _ _ q => (partials b q).Sx i) (fun _ _ q => (partials b q).Sy i)
      (continuous_M b i p.gap) (continuous_Sy b i p.gap)

theorem normal_M (hx : 0 < x) (h₀ : 0 < x₀) (i : Fin (r+1)) :
    (m).M i x (p.z*x) = L s x x₀ * (m).M i x₀ (p.z*x₀) := by
  apply scalar_transport s (f := fun t => (m).M i t (p.z*t)) _ hx h₀
  intro t ht
  have q := ray_mem p ht
  have d := partials_on b p.gap
  have ib := ibp_on b p.gap
  have sys := moments_full q (d q) ib (transport_of_ibp q d ib (mixedT b q))
    (scaling b q) (weights q d)
  apply radial_M ht sys i
  exact joint (region_open s p.gap) q (f := (m).M i) (u := dx ((m).M i)) (v := dy ((m).M i))
    (fun _ _ h => (d h).Mx i) (fun _ _ h => (d h).My i)
    (continuous_Mx b i p.gap) (continuous_My b i p.gap)

theorem radial_F (hx : 0 < x) :
    HasDerivAt (fun t => (m).F t (p.z*t))
      (dx (m).F x (p.z*x) + p.z * dy (m).F x (p.z*x)) x := by
  have q := ray_mem p hx
  have D := (joint (region_open s p.gap) q (f := (m).F) (u := dx (m).F) (v := dy (m).F)
    (fun _ _ h => (partials b h).Fx) (fun _ _ h => (partials b h).Fy)
    (continuous_Fx b p.gap) (continuous_Fy b p.gap)).hasFDerivAt
  have X := D.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (p.z*x)))
  have Y := D.comp_hasDerivAt (p.z*x) ((hasDerivAt_const (p.z*x) x).prodMk (hasDerivAt_id' (p.z*x)))
  convert! D.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk ((hasDerivAt_id' x).const_mul p.z)) using 1
  rw [show ((1,p.z*1) : ℝ × ℝ) = (1,0) + p.z • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, X.unique (partials b q).Fx, Y.unique (partials b q).Fy, smul_eq_mul]

/-- One scalar F and one S component per eigenvalue. -/
abbrev RayState (k : ℕ) := ℝ × (Fin k → ℝ)

def restrictState {k : ℕ} (v : Full k) : RayState k := (v .F, fun i => v (.S i))

def reconstruct (s : Spectrum (r+1)) (x₀ : ℝ) (v : Full (r+1))
    (x : ℝ) (w : RayState (r+1)) : Full (r+1)
  | .F => w.1
  | .S i => w.2 i
  | .M i => L s x x₀ * v (.M i)
  | .T i => x/x₀ * L s x x₀ * v (.T i)

def along (x : ℝ) := (m).state x (p.z*x)

theorem reconstruct_normal (hx : 0 < x) (h₀ : 0 < x₀) :
    reconstruct s x₀ (along p b x₀) x (restrictState (along p b x)) = along p b x := by
  funext j
  cases j with
  | F => rfl
  | S i => rfl
  | M i => exact (normal_M p b hx h₀ i).symm
  | T i => exact (transport_T s b i p.z hx h₀).symm

/-- The RHS uses only the fixed initial state and the current k+1 entries. -/
def RayIVP (x₀ : ℝ) (v : Full (r+1)) (w : ℝ → RayState (r+1)) : Prop :=
  w x₀ = restrictState v ∧ ∀ x, 0 < x →
    let V := reconstruct s x₀ v x (w x)
    let B := (∑ j, V (.T j)) / x
    let C := (∑ j, s.lam j * V (.S j)) / (p.z*x)
    HasDerivAt (fun t => (w t).1) (B + p.z*C) x ∧
    ∀ i, HasDerivAt (fun t => (w t).2 i)
      ((1 - p.z / s.lam i) * V (.M i) +
        p.z / s.lam i * (P1.a s i * C - V (.S i) / 2)) x

theorem reduction (h₀ : 0 < x₀) :
    RayIVP p x₀ (along p b x₀) (fun t => restrictState (along p b t)) ∧
    ∀ x, 0 < x →
      reconstruct s x₀ (along p b x₀) x (restrictState (along p b x)) = along p b x := by
  refine ⟨⟨rfl, ?_⟩, fun _ hx => reconstruct_normal p b hx h₀⟩
  intro x hx
  dsimp only
  rw [reconstruct_normal p b hx h₀]
  have wt := weights (ray_mem p hx) (partials_on b p.gap)
  simp only [along, Moments.state, restrictState, ← wt.Fx, ← wt.Fy]
  refine ⟨radial_F p b hx, fun i => ?_⟩
  convert! P1.radial_S (normal_radial_data p b) hx i using 1
  unfold P1.a
  simp only [div_eq_mul_inv]
  ring

end HGM.Transport
