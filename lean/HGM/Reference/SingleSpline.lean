module
public import HGM.Fourier.Spline

@[expose] public section
noncomputable section
open MeasureTheory Set HGM.Normal HGM.Normal.Direction HGM.Fourier.Spline
namespace HGM.Reference.SingleSpline

variable {n : ℕ} (s : Spectrum (n+1)) (hm : ∀ i, s.mult i = 2)
include hm

theorem projected_law :
    (dirichlet (shape s)).map (Z s) = law s.lam := by
  have ha : shape s = fun _ => 1 := by
    funext i
    norm_num [shape, hm]
  rw [ha]
  rfl

theorem law_ac : law s.lam ≪ volume := by
  rw [← projected_law s hm]
  exact Z_ac s

theorem direction_law (b : OrthonormalBasis (Index s) ℝ (Space s)) :
    (standard (Index s)).map (Z s ∘ W s b) = law s.lam := by
  rw [← Measure.map_map (measurable_Z s) (measurable_W s b), W_law, projected_law s hm]

open ProbabilityTheory

theorem law_prob : IsProbabilityMeasure (law s.lam) := by
  rw [← projected_law s hm]
  let := dirichlet_prob _ (shape_pos s)
  constructor
  rw [Measure.map_apply (measurable_Z s) MeasurableSet.univ, preimage_univ, measure_univ]

/-- The original knots each occur once. The derivative represents the density a.e. -/
theorem density_ae :
    total s =ᵐ[volume] fun t =>
      (((n+1 : ℕ) : ℝ)-1) / width s * basis s.lam (width s) t := by
  let := law_prob s hm
  have hd := (cdf (law s.lam)).ae_hasDerivAt
  rw [measure_cdf] at hd
  have he : (fun x => (law s.lam).real (Iic x)) = ⇑(cdf (law s.lam)) :=
    funext fun x => (cdf_eq_real _ x).symm
  have hw := width_pos s
  have hn : 0 < ((n+1 : ℕ) : ℝ)-1 := by
    have h : (1:ℕ) < n+1 := s.two_le
    exact sub_pos.mpr (by exact_mod_cast h)
  filter_upwards [hd] with t ht
  rw [total, projected_law s hm, basis, he, ht.deriv]
  field_simp

theorem spline_law :
    law s.lam = volume.withDensity (fun t => ENNReal.ofReal
      ((((n+1 : ℕ) : ℝ)-1) / width s * basis s.lam (width s) t)) := by
  let := law_prob s hm
  refine (Measure.withDensity_rnDeriv_eq _ _ (law_ac s hm)).symm.trans ?_
  apply withDensity_congr_ae
  filter_upwards [density_ae s hm, Measure.rnDeriv_lt_top (law s.lam) volume] with t ht hf
  rw [← ht, total, projected_law s hm, ENNReal.ofReal_toReal hf.ne]

theorem direct (b : OrthonormalBasis (Index s) ℝ (Space s)) (x y : ℝ) :
    F s b x y = ∫ t in band s, (((n+1 : ℕ) : ℝ)-1) / width s *
      basis s.lam (width s) t * (chi s.n).real (Iic (min x (y/t))) := by
  rw [F_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (density_ae s hm)] with t ht
  rw [ht]

end HGM.Reference.SingleSpline
