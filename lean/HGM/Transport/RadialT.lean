module

public import HGM.Regularity
public import HGM.Transport.RadialM

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
namespace HGM.Transport

variable {r : ℕ} (s : Spectrum (r + 1)) {x x₀ : ℝ}

private def coeff : ℝ := (1 / 2 : ℝ) ^ ((s.n : ℝ) / 2) / Real.Gamma (s.n / 2)

private theorem density_weight (hx : 0 < x) :
    ChiSq.density s.n x = coeff s * weight s x := by
  unfold ChiSq.density ProbabilityTheory.gammaPDFReal coeff weight
  rw [ite_eq_left hx.le, show -((1/2 : ℝ) * x) = -x/2 by ring, mul_assoc]

theorem density_ratio (hx : 0 < x) (h₀ : 0 < x₀) :
    ChiSq.density s.n x / ChiSq.density s.n x₀ = L s x x₀ := by
  have hn : (0 : ℝ) < s.n := by exact_mod_cast Normal.n_pos s
  have hc : 0 < coeff s := by
    unfold coeff
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))
  rw [density_weight s hx, density_weight s h₀, mul_div_mul_left _ _ hc.ne', weight_ratio s hx h₀]

variable (b : OrthonormalBasis (Normal.Index s) ℝ (Normal.Space s))

theorem radial_T (i : Fin (r+1)) (c : ℝ) (hx : 0 < x) :
    (Normal.moments s b).T i x (c*x) =
      x * ChiSq.density s.n x * Normal.cumulative s i c := by
  rw [Normal.T_factor b i hx, mul_div_cancel_right₀ _ hx.ne']

/-- The angular factor comes from the normal model and may vanish. -/
theorem transport_T (i : Fin (r+1)) (c : ℝ) (hx : 0 < x) (h₀ : 0 < x₀) :
    (Normal.moments s b).T i x (c*x) =
      (x/x₀) * L s x x₀ * (Normal.moments s b).T i x₀ (c*x₀) := by
  have hn : (0 : ℝ) < s.n := by exact_mod_cast Normal.n_pos s
  have hp : 0 < ChiSq.density s.n x₀ :=
    ProbabilityTheory.gammaPDFReal_pos (by positivity) (by norm_num) h₀
  rw [radial_T s b i c hx, radial_T s b i c h₀, ← density_ratio s hx h₀]
  field_simp


end HGM.Transport
