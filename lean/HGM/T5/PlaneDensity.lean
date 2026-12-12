module
public import HGM.Direction.Identities
public import HGM.T5.Weights

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory HGM.Normal HGM.Normal.Direction
namespace HGM.T5.Weights
variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))

def planeDensity (p : Plane) : ℝ :=
  if 0 < p.1 then ChiSq.density s.n p.1 / p.1 * total s (p.2 / p.1) else 0

theorem density_integrable : Integrable (planeDensity s) := by
  let := dirichlet_prob _ (shape_pos s)
  have ht : Integrable (total s) := by
    rw [← integrableOn_univ]
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)
  have hm : Measurable (total s) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hd : Measurable (planeDensity s) := by
    unfold planeDensity ChiSq.density
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((((measurable_gammaPDFReal _ _).comp measurable_fst).div measurable_fst).mul
        (hm.comp (measurable_snd.div measurable_fst))) measurable_const
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hd.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with x
    by_cases h : 0 < x
    · simpa only [planeDensity, ite_eq_left h] using
        (ht.comp_div h.ne').const_mul (ChiSq.density s.n x / x)
    · simp [planeDensity,h]
  · have hi := (integrable_indicator_iff measurableSet_Ioi).mpr
      (ChiSq.integrable_density (n_pos s))
    refine (hi.norm.mul_const (∫ t, ‖total s t‖)).congr (ae_of_all _ fun x => ?_)
    by_cases h : 0 < x
    · simp only [planeDensity, ite_eq_left h, indicator_of_mem (mem_Ioi.mpr h), norm_mul,
        Real.norm_eq_abs, abs_div, integral_const_mul]
      rw [Measure.integral_comp_div (fun t => |total s t|), smul_eq_mul,
        ← mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr h.ne')]
    · simp [planeDensity,h,indicator]

theorem f_density (φ : Test Plane) :
    pair (f s b) φ = ∫ p, planeDensity s p • φ.val p := by
  let := dirichlet_prob _ (shape_pos s)
  let := chi_prob (n_pos s)
  let u := fun q : ℝ × (Fin k → ℝ) => φ.val (q.1, q.1 * Z s q.2)
  have hm := (smooth φ).continuous.measurable
  have hu : Measurable u := hm.comp (measurable_fst.prodMk
    (measurable_fst.mul ((measurable_Z s).comp measurable_snd)))
  obtain ⟨C,hC⟩ := (compact φ).exists_bound_of_continuous (smooth φ).continuous
  have hi : Integrable u ((chi s.n).prod (dirichlet (shape s))) :=
    (integrable_const C).mono' hu.aestronglyMeasurable (ae_of_all _ fun q => hC _)
  have hj : Integrable (fun p => planeDensity s p • φ.val p) :=
    (density_integrable s).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (smooth φ).continuous (compact φ)
  rw [f_pair]
  calc
    _ = ∫ q, u q ∂(chi s.n).prod (dirichlet (shape s)) := by
      rw [← X_W_law s b, integral_map ((measurable_X s b).prodMk
        (measurable_W s b)).aemeasurable hu.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [X_pos s b] with v hp
      simp only [u, point, Z_W, mul_div_cancel₀ _ hp.ne']
    _ = _ := by
      rw [Measure.volume_eq_prod] at hj ⊢
      rw [integral_prod _ hj, integral_prod _ hi, chi, gammaMeasure,
        integral_withDensity_eq_integral_toReal_smul
          (show Measurable (gammaPDF (s.n/2) (1/2)) from
            (measurable_gammaPDFReal _ _).ennreal_ofReal)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:ℝ)] with x hx
      rcases lt_or_gt_of_ne hx with h|h
      · simp [planeDensity, gammaPDF, gammaPDFReal, not_le.mpr h, not_lt.mpr h.le]
      have hp : (0:ℝ) < s.n := by exact_mod_cast n_pos s
      have hn := gammaPDFReal_nonneg (show 0 < (s.n:ℝ)/2 by positivity)
        (show (0:ℝ) < 1/2 by norm_num) x
      let a := fun t : ℝ => φ.val (x,x*t)
      have ha : Measurable a := by unfold a; fun_prop
      have he (y : ℝ) : planeDensity s (x,y) • φ.val (x,y) =
          (ChiSq.density s.n x / x) • (total s (y/x) • a (y/x)) := by
        simp only [planeDensity, ite_eq_left h, a, mul_div_cancel₀ _ hx, mul_smul]
      simp_rw [he]
      rw [integral_smul, Measure.integral_comp_div (fun t => total s t • a t),
        abs_of_pos h, smul_smul, div_mul_cancel₀ _ hx]
      unfold total
      rw [integral_rnDeriv_smul (Z_ac s), integral_map (measurable_Z s).aemeasurable
        ha.aestronglyMeasurable]
      simp only [gammaPDF, ENNReal.toReal_ofReal hn, ChiSq.density, u, a]

end HGM.T5.Weights
