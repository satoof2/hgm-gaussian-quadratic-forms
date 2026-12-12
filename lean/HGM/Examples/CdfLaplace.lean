module
public import HGM.Examples.Exterior
public import HGM.T5.LaplaceModel

@[expose] public section
noncomputable section
open Matrix MeasureTheory Set Real
open scoped InnerProductSpace
namespace HGM.Examples.CdfLaplace
open HGM.Normal HGM.Examples.Exterior

variable {n : ℕ} {A B : Mat n} {s t : ℝ}

theorem threshold {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {q w : Ω → ℝ} (hq : Measurable q) (h0 : ∀ z, 0 ≤ q z) (hw : Integrable w μ)
    (hs : 0 < s) :
    (∫ x in Ioi (0 : ℝ), exp (-s*x) * ∫ z in {z | q z ≤ x}, w z ∂μ) =
    s⁻¹ * ∫ z, exp (-s*q z) * w z ∂μ := by
  let f := fun x z => {z | q z ≤ x}.indicator w z
  have hi : Integrable (Function.uncurry (fun x z => exp (-s*x) * f x z))
      ((volume.restrict (Ici 0)).prod μ) := by
    have hx := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
    have hm : MeasurableSet {p : ℝ × Ω | q p.2 ≤ p.1} :=
      measurableSet_le (hq.comp measurable_snd) measurable_fst
    refine ((hx.integrable.mul_prod hw).indicator hm).congr (ae_of_all _ fun p => ?_)
    simp [indicator, Function.uncurry, f, mul_ite]
  rw [← integral_Ici_eq_integral_Ioi]
  have he (x : ℝ) : (∫ z in {z | q z ≤ x}, w z ∂μ) = ∫ z, f x z ∂μ :=
    (integral_indicator (measurableSet_le hq measurable_const)).symm
  simp_rw [he, ← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with z
  have e (x) : exp (-s*x) * f x z = (Ici (q z)).indicator (fun x => exp (-s*x) * w z) x := by
    simp [f, indicator, mul_ite]
  simp_rw [e]
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr (h0 z)), integral_Ici_eq_integral_Ioi,
    integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
  ring

def transform (A B : Mat n) (s t : ℝ) :=
  ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), exp (-(s*x+t*y)) * cdf A B x y

theorem Q_continuous (A : Mat n) : Continuous (fun z : Vec (Fin n) => Q A z) := by
  unfold Q dotProduct mulVec
  simp only [dotProduct]
  fun_prop

theorem Q_nonneg (ha : A.PosDef) (z : Fin n → ℝ) : 0 ≤ Q A z := by
  simpa [Q] using ha.posSemidef.dotProduct_mulVec_nonneg z

theorem transform_law (ha : A.PosDef) (hb : B.PosDef) (hs : 0 < s) (ht : 0 < t) :
    transform A B s t = (s*t)⁻¹ * ∫ z, exp (-(s*Q A z+t*Q B z)) ∂standard (Fin n) := by
  let μ := standard (Fin n)
  let w := fun z : Vec (Fin n) => exp (-s*Q A z)
  have hw : Integrable w μ := by
    refine (integrable_const (1:ℝ)).mono' ((continuous_const.mul
      (Q_continuous A)).rexp.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Q_nonneg ha _)
  have inner (y : ℝ) : (∫ x in Ioi (0 : ℝ), exp (-(s*x+t*y)) * cdf A B x y) =
      s⁻¹ * (exp (-t*y) * ∫ z in {z | Q B z ≤ y}, w z ∂μ) := by
    let D := {z : Vec (Fin n) | Q B z ≤ y}
    have hD : MeasurableSet D := measurableSet_le (Q_continuous B).measurable measurable_const
    have e (x : ℝ) : cdf A B x y =
        ∫ z in {z | Q A z ≤ x}, (D.indicator (fun _ => (1 : ℝ))) z ∂μ := by
      rw [integral_indicator hD, Measure.restrict_restrict hD, inter_comm, setIntegral_const,
        smul_eq_mul, mul_one]
      rfl
    have h := threshold (Q_continuous A).measurable (fun z => Q_nonneg ha z)
      ((integrable_const (μ := μ) (1:ℝ)).indicator hD) hs
    have hwD : (fun z : Vec (Fin n) => exp (-s*Q A z) * D.indicator (fun _ => (1:ℝ)) z) =
        D.indicator w := by
      funext z
      simp [indicator, w, mul_ite]
    rw [hwD, integral_indicator hD] at h
    rw [mul_left_comm, ← h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [e, ← mul_assoc, ← exp_add, show -t*y + -s*x = -(s*x+t*y) by ring]
  unfold transform
  simp_rw [inner]
  rw [integral_const_mul, threshold (Q_continuous B).measurable (fun z => Q_nonneg hb z) hw ht,
    mul_inv, mul_assoc]
  congr 2
  apply integral_congr_ae
  filter_upwards with z
  unfold w
  rw [← exp_add]
  congr 1
  ring

theorem inner_Q (A : Mat n) (z : Vec (Fin n)) :
    ⟪A.toEuclideanLin z,z⟫_ℝ = Q A z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem Q_one (z : Vec (Fin n)) : Q 1 z = ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Q, one_mulVec]

def precision (A B : Mat n) (s t : ℝ) := 1 + (2*s) • A + (2*t) • B

theorem precision_pos (ha : A.PosDef) (hb : B.PosDef) (hs : 0 < s) (ht : 0 < t) :
    (precision A B s t).PosDef :=
  (Matrix.PosDef.one.add (ha.smul (by positivity : 0 < 2*s))).add (hb.smul (by positivity))

theorem standard_integral (g : Vec (Fin n) → ℝ) :
    (∫ z, g z ∂standard (Fin n)) = ∫ z, Normal.pdf z * g z := by
  have h : Continuous (Normal.pdf (ι := Fin n)) := by unfold Normal.pdf; fun_prop
  have hn (z : Vec (Fin n)) : 0 ≤ Normal.pdf z := by unfold Normal.pdf scale; positivity
  rw [standard, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

theorem gaussian (ha : A.PosDef) (hb : B.PosDef) (hs : 0 < s) (ht : 0 < t) :
    (∫ z, exp (-(s*Q A z+t*Q B z)) ∂standard (Fin n)) =
      (√(precision A B s t).det)⁻¹ := by
  obtain ⟨R,_,hR,hd⟩ := factor (precision_pos ha hb hs ht)
  have hd' : LinearMap.det R.toEuclideanLin = √(precision A B s t).det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hd]
  have hp := Real.sqrt_pos.mpr (precision_pos ha hb hs ht).det_pos
  have hc : Continuous (Normal.pdf (ι := Fin n)) := by unfold Normal.pdf; fun_prop
  have norm : (∫ z : Vec (Fin n), Normal.pdf z) = 1 := by
    simpa using (standard_integral (n := n) (fun _ => 1)).symm
  have e (z : Vec (Fin n)) :
      Normal.pdf z * exp (-(s*Q A z+t*Q B z)) = Normal.pdf (R.toEuclideanLin z) := by
    have hq : ‖R.toEuclideanLin z‖^2 = ‖z‖^2 + 2*s*Q A z + 2*t*Q B z := by
      rw [← Q_one, ← Q_one z]
      change Q 1 (R *ᵥ z.ofLp) = _
      rw [← congruence, mul_one, hR]
      simp [precision,Q,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul]
    unfold Normal.pdf
    rw [mul_assoc, ← exp_add, hq]
    congr 2
    ring
  rw [standard_integral]
  simp_rw [e]
  rw [← integral_map R.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
    hc.aestronglyMeasurable, Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (hd'.trans_ne hp.ne'), integral_smul_measure, norm, hd', abs_of_pos (inv_pos.mpr hp),
      ENNReal.toReal_ofReal (inv_pos.mpr hp).le, smul_eq_mul, mul_one]

theorem double_laplace (ha : A.PosDef) (hb : B.PosDef) (hs : 0 < s) (ht : 0 < t) :
    transform A B s t = 1 / (s*t*√(precision A B s t).det) := by
  rw [transform_law ha hb hs ht, gaussian ha hb hs ht, one_div, ← mul_inv]

open HGM.Normal.Spectral HGM.T5.LaplaceModel in
theorem identity_product (hb : B.PosDef) (hk : 2 ≤ (values hb).card)
    (hs : 0 < s) (ht : 0 < t) :
    transform 1 B s t = (s*t)⁻¹ *
      T5.Laplace.F (shape (spectrum hb hk)) (spectrum hb hk).lam s t := by
  let p := spectrum hb hk
  let b := EuclideanSpace.basisFun (Index p) ℝ
  rw [transform_law Matrix.PosDef.one hb hs ht, ← hat_f p b hs ht, hat_f_sample]
  have h := standard_coordinates hb hk
  have hc : Measurable (fun z => T5.Laplace.K s t (X p b z) (Y p b z)) := by
    have hm := measurable_R p b
    unfold T5.Laplace.K X Y
    fun_prop
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [p,b,X_coordinates,Y_coordinates,inner_Q,Q_one,T5.Laplace.K]

end HGM.Examples.CdfLaplace
