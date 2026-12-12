module

public import Mathlib.Analysis.Fourier.FourierTransform
public import HGM.Fourier.Gamma
public import HGM.Dirichlet

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory ProbabilityTheory Complex HGM.Normal
open scoped ENNReal
namespace HGM.Fourier

variable {k : ℕ} (S : Spectrum k) (e : OrthonormalBasis (Index S) ℝ (Space S))

def L₀ : ℝ := S.lam ⟨k-1, by have := S.two_le; omega⟩ -
  S.lam ⟨0, by have := S.two_le; omega⟩

theorem L₀_pos : 0 < L₀ S := by
  apply sub_pos.mpr
  apply S.ordered
  simp only [Fin.lt_def]
  have := S.two_le
  omega

def V (i : Fin k) (x : Space S) := (1/2 : ℝ) * R S e i x
def B₀ (x : Space S) := ∑ i, V S e i x
def D (x : Space S) := Y S e x / X S e x

@[fun_prop] theorem measurable_V (i : Fin k) : Measurable (V S e i) :=
  measurable_const.mul (measurable_R S e i)

theorem V_nonneg (i : Fin k) (x : Space S) : 0 ≤ V S e i x := by
  unfold V R
  positivity

theorem V_law (i : Fin k) :
    (standard (Index S)).map (V S e i) = gammaMeasure (shape S i) 1 := by
  change (standard (Index S)).map ((fun y : ℝ => 1/2 * y) ∘ R S e i) = _
  rw [← Measure.map_map (by fun_prop) (measurable_R S e i), R_law]
  exact (gamma_unit_rate _ (by norm_num : (0:ℝ) < 1/2)).map_eq

theorem V_joint :
    (standard (Index S)).map (fun x i => V S e i x) =
      Measure.pi (fun i => gammaMeasure (shape S i) 1) := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (shape S i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (shape_pos S i) one_pos
  have h := measurePreserving_pi _ _
    (fun i => gamma_unit_rate (shape S i) (by norm_num : (0:ℝ) < 1/2))
  rw [← h.map_eq]
  have hj := joint_law S e
  unfold chi at hj
  unfold shape
  rw [← hj, Measure.map_map h.measurable (measurable_pi_iff.mpr (measurable_R S e))]
  rfl

theorem V_integrable (i : Fin k) : Integrable (V S e i) (standard (Index S)) := by
  have h : Integrable (fun x : ℝ => (x:ℂ)) ((standard (Index S)).map (V S e i)) := by
    rw [V_law]
    simpa [kernel] using gamma_weighted_integrable 0 0 (shape_pos S i)
  simpa [Function.comp_def] using
    ((integrable_map_measure h.aestronglyMeasurable (measurable_V S e i).aemeasurable).mp h).re

variable (s : ℝ)
def d (i : Fin k) := (s - S.lam i) / L₀ S
def projection (x : Space S) := B₀ S e x * (s - D S e x) / L₀ S

theorem projection_eq : ∀ᵐ x ∂standard (Index S),
    projection S e s x = ∑ i, d S s i * V S e i x := by
  filter_upwards [X_pos S e] with x hx
  have hb : B₀ S e x = 1/2 * X S e x := by simp [B₀, V, X, Finset.mul_sum]
  rw [projection, hb, D]
  calc
    _ = (s * X S e x - Y S e x) / L₀ S * (1/2) := by
      field_simp [hx.ne', (L₀_pos S).ne']

    _ = _ := by
      rw [X, Y, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold d V
      ring

theorem measurable_projection : Measurable (projection S e s) := by
  have hx : Measurable (X S e) := Finset.measurable_sum _ fun i _ => measurable_R S e i
  have hy : Measurable (Y S e) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_R S e i)
  have hb : Measurable (B₀ S e) := Finset.measurable_sum _ fun i _ => measurable_V S e i
  unfold projection D
  fun_prop

def weighted (i : Fin k) : Measure ℝ :=
  ((standard (Index S)).withDensity fun x => ENNReal.ofReal (V S e i x)).map (projection S e s)

instance weighted_finite (i : Fin k) : IsFiniteMeasure (weighted S e s i) := by
  have := isFiniteMeasure_withDensity
    ((ofReal_integral_eq_lintegral_ofReal (V_integrable S e i)
      (Filter.Eventually.of_forall (V_nonneg S e i))).symm.trans_ne ENNReal.ofReal_ne_top)
  unfold weighted
  infer_instance

theorem integral_weighted (i : Fin k) (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ y, f y ∂weighted S e s i) =
      ∫ x, (V S e i x : ℂ) * f (projection S e s x) ∂standard (Index S) := by
  rw [weighted, integral_map (measurable_projection S e s).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_V S e i).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (V_nonneg S e i _), real_smul]

/-- Angular frequency, with negative sign. -/
def transform (μ : Measure ℝ) (t : ℝ) := ∫ y, exp (-(I*t) * y) ∂μ

theorem transform_fourier (μ : Measure ℝ) (t : ℝ) :
    transform μ t = Fourier.fourierIntegral Real.fourierChar μ
      (fun _ => (1:ℂ)) (t / (2 * Real.pi)) := by
  rw [transform, Fourier.fourierIntegral_def]
  apply integral_congr_ae
  filter_upwards with y
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_one]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]


variable (i : Fin k) (t : ℝ)

def factor (j : Fin k) (v : ℝ) : ℂ :=
  (if j = i then (v:ℂ) else 1) * kernel t (d S s j) v

private lemma factor_prod (v : Fin k → ℝ) :
    (∏ j, factor S s i t j (v j)) =
      (v i:ℂ) * exp (-(I*t) * ↑(∑ j, d S s j * v j)) := by
  simp only [factor, kernel, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true, ← Complex.exp_sum, ofReal_sum, ofReal_mul, Finset.mul_sum]
  simp [mul_assoc]

theorem transform_separate :
    transform (weighted S e s i) t =
      ∏ j, ∫ v, factor S s i t j v ∂gammaMeasure (shape S j) 1 := by
  let f := fun v : Fin k → ℝ => ∏ j, factor S s i t j (v j)
  have hm : Measurable f := by
    apply Finset.measurable_prod
    intro j _
    unfold factor kernel
    split <;> fun_prop
  rw [transform, integral_weighted S e s i _ (by fun_prop)]
  calc
    _ = ∫ v, f v ∂(standard (Index S)).map (fun x i => V S e i x) := by
      rw [integral_map (measurable_pi_iff.mpr (measurable_V S e)).aemeasurable
        hm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [projection_eq S e s] with x hx
      rw [hx]
      exact (factor_prod S s i t (fun j => V S e j x)).symm
    _ = _ := by
      rw [V_joint]

      have hp : ∀ j, IsProbabilityMeasure (gammaMeasure (shape S j) 1) :=
        fun j => isProbabilityMeasure_gammaMeasure (shape_pos S j) one_pos
      let := hp
      exact integral_fintype_prod_eq_prod (μ := fun j => gammaMeasure (shape S j) 1) (factor S s i t)



def productFormula : ℂ := (shape S i : ℂ) * (b t (d S s i))⁻¹ *
  ∏ j, b t (d S s j) ^ (-(shape S j : ℂ))

theorem weighted_transform : transform (weighted S e s i) t = productFormula S s i t := by
  rw [transform_separate]
  calc
    _ = ∏ j, (if j = i then (shape S j:ℂ) * (b t (d S s j))⁻¹ else 1) *
        b t (d S s j) ^ (-(shape S j:ℂ)) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · have hn : b t (d S s j) ≠ 0 := fun h => by simpa [h] using b_re t (d S s j)
        simp only [factor, ite_eq_left hj, gamma_weighted t _ (shape_pos S j),
          cpow_sub _ _ hn, cpow_one, div_eq_mul_inv]
        ring
      · simp only [factor, ite_eq_right hj, one_mul, gamma_transform t _ (shape_pos S j)]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [productFormula]

theorem weighted_mass : (weighted S e s i).real Set.univ = shape S i := by
  have h := weighted_transform S e s i 0
  simpa [transform, productFormula, b, integral_const, real_smul] using h

end HGM.Fourier
