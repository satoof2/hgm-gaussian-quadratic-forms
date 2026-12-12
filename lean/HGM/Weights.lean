module

public import HGM.Probability
public import HGM.System
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory Set Filter Topology

namespace HGM.Normal

variable {k : ℕ} {s : Spectrum k} {g : Gap k}
  {b : OrthonormalBasis (Index s) ℝ (Space s)} {x y : ℝ}

-- For fixed a, the integral of Z-a is minimized by keeping exactly Z ≤ a
-- inside the fixed event. This avoids differentiating an indicator function.
private theorem threshold_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} {E : ℝ → Set Ω} {A : Set Ω}
    {H : ℝ → ℝ} {a h f : ℝ}
    (he : ∀ t w, w ∈ E t ↔ Z w ≤ t ∧ w ∈ A)
    (me : ∀ t, MeasurableSet (E t)) (hi : ∀ t, IntegrableOn Z (E t) μ)
    (eq : ∀ t, H t = ∫ w in E t, Z w ∂μ)
    (dh : HasDerivAt H h a) (df : HasDerivAt (fun t => μ.real (E t)) f a) :
    h = a * f := by
  let L := fun t => H t - a * μ.real (E t)
  have rep (t) : L t = ∫ w, (E t).indicator (fun w => Z w - a) w ∂μ := by
    unfold L
    rw [integral_indicator (me t), integral_sub (hi t) (integrable_const a),
      setIntegral_const, eq t, smul_eq_mul, mul_comm a]
  have int (t) : Integrable ((E t).indicator (fun w => Z w - a)) μ :=
    (integrable_indicator_iff (me t)).mpr ((hi t).sub (integrable_const a))
  have min : IsLocalMin L a := by
    apply Eventually.of_forall
    intro t
    rw [rep a, rep t]
    apply integral_mono (int a) (int t)
    intro w
    by_cases ha : w ∈ E a <;> by_cases ht : w ∈ E t <;> simp [ha, ht]
    · exact ((he a w).mp ha).1
    · exact le_of_not_ge fun hz => ha ((he a w).mpr ⟨hz, ((he t w).mp ht).2⟩)
  exact sub_eq_zero.mp ((dh.sub (df.const_mul a)).deriv.symm.trans min.deriv_eq_zero)

private theorem event_integrable (s : Spectrum k)
    (b : OrthonormalBasis (Index s) ℝ (Space s)) (x y : ℝ) (i : Fin k) :
    Integrable (R s b i) ((standard (Index s)).restrict (event s b x y)) := by
  apply Measure.integrableOn_of_bounded (measure_ne_top _ _)
    (measurable_R s b i).aestronglyMeasurable (M := x)
  filter_upwards [ae_restrict_mem (measurable_event s b x y)] with w hw
  have nn (j : Fin k) : 0 ≤ R s b j w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (nn i)]
  exact (Finset.single_le_sum (f := fun j => R s b j w) (fun j _ => nn j)
    (Finset.mem_univ i)).trans hw.1

theorem sum_T (d : Partials (moments s b) x y) :
    (∑ i, (moments s b).T i x y) = x * dx (F s b) x y := by
  refine threshold_deriv (μ := standard (Index s)) (Z := X s b)
    (E := fun t => event s b t y) (A := {w | Y s b w ≤ y})
    (H := fun t => ∑ i, G s b i t y) (fun _ _ => Iff.rfl)
    (fun t => measurable_event s b t y) ?_ ?_
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d.Gx i)) d.Fx
  · intro t
    exact integrable_finsetSum _ fun i _ => event_integrable s b t y i
  · intro t
    exact (integral_finsetSum _ fun i _ => event_integrable s b t y i).symm

theorem sum_S (d : Partials (moments s b) x y) :
    (∑ i, s.lam i * (moments s b).S i x y) = y * dy (F s b) x y := by
  have hi (t) (i : Fin k) := (event_integrable s b x t i).const_mul (s.lam i)
  refine threshold_deriv (μ := standard (Index s)) (Z := Y s b)
    (E := fun t => event s b x t) (A := {w | X s b w ≤ x})
    (H := fun t => ∑ i, s.lam i * G s b i x t) (fun _ _ => and_comm)
    (measurable_event s b x) ?_ ?_
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (d.Gy i).const_mul (s.lam i))) d.Fy
  · intro t
    exact integrable_finsetSum _ fun i _ => hi t i
  · intro t
    unfold Y G
    rw [integral_finsetSum _ (fun i _ => hi t i)]
    simp_rw [integral_const_mul]

variable (p : (x,y) ∈ region s g) (d : OnRegion s g (Partials (moments s b)))

include p d

theorem sum_M :
    (∑ i, (moments s b).M i x y) = x * (moments s b).f x y := by
  have ev : ∀ᶠ t in 𝓝 y, (x,t) ∈ region s g :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((region_open s g).eventually_mem p)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (d p).Ty i
  exact h.unique (((d p).Fxy.const_mul x).congr_of_eventuallyEq
    (ev.mono fun _ ht => sum_T (d ht)))

theorem sum_lam_M :
    (∑ i, s.lam i * (moments s b).M i x y) = y * (moments s b).f x y := by
  have ev : ∀ᶠ t in 𝓝 x, (t,y) ∈ region s g :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      ((region_open s g).eventually_mem p)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((d p).Sx i).const_mul (s.lam i)
  exact h.unique (((d p).Fyx.const_mul y).congr_of_eventuallyEq
    (ev.mono fun _ ht => sum_S (d ht)))

theorem weights : Weights s (moments s b) x y := by
  have hx := x_ne_zero p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_T (d p), mul_div_cancel_left₀ _ hx]
    rfl
  · rw [sum_S (d p), mul_div_cancel_left₀ _ (y_ne_zero p)]
    rfl
  · rw [sum_M p d, mul_div_cancel_left₀ _ hx]
  · simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_lam_M p d, sum_M p d,
      ← mul_assoc, z, div_mul_cancel₀ _ hx, sub_self]

omit p d

/-- Conditional on the pointwise regularity and identities supplied by L4d. -/
theorem reduced_of_regularity {r : ℕ} {s : Spectrum (r+1)} {g : Gap (r+1)}
    {b : OrthonormalBasis (Index s) ℝ (Space s)}
    (p : (x,y) ∈ region s g) (d : OnRegion s g (Partials (moments s b)))
    (ibp : OnRegion s g (IBP s (moments s b))) (mixed : MixedT (moments s b) x y)
    (sc : Scaling s (moments s b) x y) :
    ReducedSystem s x y (fun t u => reduce ((moments s b).state t u)) :=
  moments_reduced p d ibp mixed sc (weights p d)

end HGM.Normal
