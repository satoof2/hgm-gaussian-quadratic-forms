module

public import HGM.Fourier.Inversion
public import HGM.Direction.Identities

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory Set HGM.Normal HGM.Normal.Direction
open scoped Real
namespace HGM.Fourier

variable {k : ℕ} (S : Spectrum k)

/-- The inner integral of (5) is evaluated before any direction integral. -/
def fourierDensity (i : Fin k) (s : ℝ) : ℝ :=
  shape S i / (π * L₀ S) * ∫ t in Ioi (0:ℝ), ((b t (d S s i))⁻¹ *
    ∏ j, b t (d S s j) ^ (-(shape S j:ℂ))).re

/-- No constraint is imposed on the values at eigenvalues. -/
def UsesEq5 (q : Fin k → ℝ → ℝ) : Prop :=
  ∀ i s, (∀ j, s ≠ S.lam j) → q i s = fourierDensity S i s

theorem density_ae {q : Fin k → ℝ → ℝ} (hq : UsesEq5 S q) (i : Fin k) :
    q i =ᵐ[volume] g S i := by
  have hn : ∀ᵐ s : ℝ, ∀ j, s ≠ S.lam j :=
    ae_all_iff.mpr (fun j => by simp [ae_iff])
  filter_upwards [hn, cumulative_ae S i] with s hs he
  exact (hq i s hs).trans ((equation5 S s i hs).symm.trans he)

theorem sum_density_ae : (fun s => ∑ i, g S i s) =ᵐ[volume] total S := by
  let := dirichlet_prob _ (shape_pos S)
  have hw (i : Fin k) : Integrable (fun w => w i) (dirichlet (shape S)) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
    filter_upwards [dirichlet_simplex S] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (hw.1 i), ← hw.2]
    exact Finset.single_le_sum (fun j _ => (hw.1 j).le) (Finset.mem_univ i)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (integrable_finsetSum _ fun i _ => integrable_g S i).integrableOn)
    (fun _ _ _ => Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)) ?_
  intro a ha _
  rw [integral_finsetSum _ (fun i _ => (integrable_g S i).integrableOn)]
  simp_rw [g_density S _ ha]
  rw [← integral_finsetSum _ (fun i _ => (hw i).integrableOn)]
  trans ∫ _ in Z S ⁻¹' a, (1:ℝ) ∂dirichlet (shape S)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (dirichlet_simplex S)] with w h using h.2
  · unfold total
    rw [Measure.setIntegral_toReal_rnDeriv (Z_ac S), setIntegral_const]
    simp [Measure.real, Measure.map_apply (measurable_Z S) ha]

def assemble (q : Fin k → ℝ → ℝ) (x y : ℝ) : Full k
  | .F => ∫ s in band S, (∑ i, q i s) * (chi S.n).real (Iic (min x (y/s)))
  | .T i => x * ChiSq.density S.n x * ∫ s in Iio (y/x), q i s
  | .S i => ∫ s in Ioi (y/x), y / s^2 * ChiSq.density S.n (y/s) * q i s
  | .M i => ChiSq.density S.n x * q i (y/x)

variable (e : OrthonormalBasis (Index S) ℝ (Space S)) {gap : Gap k} {x y : ℝ}

theorem assemble_eq {q : Fin k → ℝ → ℝ} (hq : UsesEq5 S q)
    (p : (x,y) ∈ region S gap) :
    assemble S q x y = (moments S e).state x y := by
  have hy : 0 < y := lt_trans (mul_pos (S.pos gap.left) p.1) p.2.1
  funext j
  cases j with
  | F =>
    change _ = Normal.F S e x y
    rw [assemble, F_integral]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (sum_density_ae S),
      ae_restrict_of_ae (ae_all_iff.mpr (density_ae S hq))] with s hs he
    exact congrArg (· * _) ((Finset.sum_congr rfl (fun i _ => he i)).trans hs)
  | T i =>
    rw [assemble, Moments.state, T_integral S e i p.1 hy]
    exact congrArg (_ * ·) (integral_congr_ae (ae_restrict_of_ae (density_ae S hq i)))
  | S i =>
    rw [assemble, Moments.state, S_integral S e i p.1 hy]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (density_ae S hq i)] with s hs using congrArg (_ * ·) hs
  | M i =>
    have hn : ∀ j, y/x ≠ S.lam j := fun j => (sub_ne_zero.mp (lam_sub_z_ne_zero p j)).symm
    rw [assemble, Moments.state, M_eq e p, smoothM, hq i _ hn, equation5 S _ i hn]
    rfl

/-- Assigning arbitrary values at the exceptional directions leaves every component unchanged. -/
theorem assemble_independent {q q' : Fin k → ℝ → ℝ} (hq : UsesEq5 S q) (hq' : UsesEq5 S q')
    (p : (x,y) ∈ region S gap) : assemble S q x y = assemble S q' x y := by
  let basis := EuclideanSpace.basisFun (Index S) ℝ
  exact (assemble_eq S basis hq p).trans (assemble_eq S basis hq' p).symm

section ReducedState
variable {r : ℕ} (σ : Spectrum (r+1)) (basis : OrthonormalBasis (Index σ) ℝ (Space σ))
  {j : Gap (r+1)}

/-- Initial data after eliminating the final mixed derivative. -/
def initialState (x y : ℝ) : Reduced (r+1) :=
  reduce (assemble σ (fourierDensity σ) x y)

theorem initialState_eq (p : (x,y) ∈ region σ j) :
    initialState σ x y = reduce ((moments σ basis).state x y) :=
  congrArg reduce (assemble_eq σ basis (q := fourierDensity σ) (fun _ _ _ => rfl) p)

theorem initialState_restore (p : (x,y) ∈ region σ j) :
    restore σ x y (initialState σ x y) = (moments σ basis).state x y := by
  rw [initialState_eq σ basis p]
  exact restore_reduce p _ (weights p (partials_on basis j)).constraint

end ReducedState
end HGM.Fourier
