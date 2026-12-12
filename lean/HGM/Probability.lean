module

public import HGM.WeakDerivative
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace
namespace HGM.Normal

variable {ι : Type} [Fintype ι]
abbrev Vec (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

def scale (n : ℕ) : ℝ := (1 / √(2 * π)) ^ n

def pdf (x : Vec ι) := scale (Fintype.card ι) * exp (-‖x‖ ^ 2 / 2)

def standard (ι : Type) [Fintype ι] : Measure (Vec ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (pdf x))

private lemma tilt {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {f : E → F} (hf : MeasurePreserving f μ ν)
    {g : F → ℝ} (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (fun x => ENNReal.ofReal (g (f x))))
      (ν.withDensity (fun y => ENNReal.ofReal (g y))) := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (hf.measurable hs)]
  exact hf.lintegral_comp (hg.ennreal_ofReal.indicator hs)

theorem invariant (e : Vec ι ≃ₗᵢ[ℝ] Vec ι) :
    MeasurePreserving e (standard ι) (standard ι) := by
  have h : Continuous (pdf (ι := ι)) := by unfold pdf; fun_prop
  simpa only [standard, pdf, e.norm_map] using tilt e.measurePreserving h.measurable

private def prodPDF (x : ι → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)

private lemma prodPDF_eq (x : Vec ι) : prodPDF (fun i => x i) = pdf x := by
  simp only [prodPDF, pdf, scale, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_div]

private lemma prod_law :
    (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (prodPDF x)) =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  classical
  have hi : Integrable (prodPDF (ι := ι)) := by
    by_contra hn
    have h := integral_undef hn
    unfold prodPDF at h
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) (fun _ => gaussianPDFReal 0 1)] at h
    simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hS := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun x => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    ← integral_indicator hS]
  have he : (univ.pi s).indicator prodPDF =
      fun x => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (by simpa [mem_pi] using hx)]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i) _).symm
    · rw [indicator_of_notMem (by simpa [mem_pi] using hx)]
      push Not at hx
      obtain ⟨i, hi'⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _)).symm
  rw [he, integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) (fun i => (s i).indicator (gaussianPDFReal 0 1))]
  simp_rw [integral_indicator (hs _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
    (ae_of_all _ (gaussianPDFReal_nonneg _ _))

theorem coordinates (ι : Type) [Fintype ι] :
    MeasurePreserving (@WithLp.ofLp 2 (ι → ℝ)) (standard ι)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  rw [← prod_law]
  have h : Measurable (prodPDF (ι := ι)) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have he (x : Vec ι) : prodPDF (@WithLp.ofLp 2 (ι → ℝ) x) = pdf x := prodPDF_eq x
  simpa only [he, standard] using tilt (PiLp.volume_preserving_ofLp ι) h

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (standard ι) := by
  constructor
  simpa using (coordinates ι).measure_preimage (MeasurableSet.univ.nullMeasurableSet)

/-- The common radial integral. Comparing the two measures at 1 eliminates
the sphere area and both density normalization constants. -/
private def radial (n : ℕ) (f : ℝ → ℝ) :=
  ∫ t in Ioi (0:ℝ), t ^ (n - 1) * exp (-t^2 / 2) * f (t^2)

private lemma normal_radial [Nonempty ι] :
    ∃ c : ℝ, ∀ f : ℝ → ℝ, (∫ x, f (‖x‖^2) ∂standard ι) = c * radial (Fintype.card ι) f := by
  refine ⟨Fintype.card ι * (volume : Measure (Vec ι)).real (Metric.ball 0 1) *
    scale (Fintype.card ι), fun f => ?_⟩
  have h : Continuous (pdf (ι := ι)) := by unfold pdf; fun_prop
  have hn (x : Vec ι) : 0 ≤ pdf x := by unfold pdf scale; positivity
  rw [standard, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  unfold pdf
  rw [integral_fun_norm_addHaar (volume : Measure (Vec ι)) (fun t => scale (Fintype.card ι) * exp (-t^2/2) * f (t^2))]
  simp only [finrank_euclideanSpace, nsmul_eq_mul, smul_eq_mul, radial, mul_assoc]
  rw [← integral_const_mul (scale (Fintype.card ι))]
  congr 2
  apply integral_congr_ae
  filter_upwards with t
  ring

private lemma gamma_radial {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ, ∀ f : ℝ → ℝ, (∫ y, f y ∂gammaMeasure (n/2) (1/2)) = c * radial n f := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨2 * ((1/2:ℝ) ^ ((n:ℝ)/2) / Gamma (n/2)), fun f => ?_⟩
  have hm : Measurable (gammaPDF (n/2) (1/2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hnn := gammaPDFReal_nonneg (show 0 < (n:ℝ)/2 by positivity) (show (0:ℝ) < 1/2 by norm_num)
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [gammaPDF, ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0:ℝ)) (by
        intro y hy
        simp [gammaPDFReal, show ¬ 0 ≤ y from hy]),
      ← restrict_Ioi_eq_restrict_Ici,
      ← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num), radial, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have he : t * (t^2) ^ ((n:ℝ)/2 - 1) = t ^ (n-1) := by
    rw [← Real.rpow_natCast_mul ht'.le, ← Real.rpow_natCast t (n-1),
      mul_comm, ← Real.rpow_add_one ht'.ne', Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]
    congr 1
    ring
  dsimp only
  rw [smul_eq_mul, show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    gammaPDFReal, ite_eq_left (sq_nonneg t), ← he, show -(1/2 * t^2) = -t^2 / 2 by ring]
  ring

def chi (n : ℕ) := gammaMeasure (n/2) (1/2)

theorem chi_prob {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (chi n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)

theorem norm_sq_law (ι : Type) [Fintype ι] [Nonempty ι] :
    MeasurePreserving (fun x : Vec ι => ‖x‖ ^ 2) (standard ι) (chi (Fintype.card ι)) := by
  have hm : Measurable (fun x : Vec ι => ‖x‖ ^ 2) := by fun_prop
  let := chi_prob (Fintype.card_pos (α := ι))
  obtain ⟨a, ha⟩ := normal_radial (ι := ι)
  obtain ⟨b, hb⟩ := gamma_radial (Fintype.card_pos (α := ι))
  change ∀ f : ℝ → ℝ, (∫ y, f y ∂chi (Fintype.card ι)) = _ at hb
  have h1 : a * radial (Fintype.card ι) 1 = 1 := by
    rw [← ha]; simp
  have h2 : b * radial (Fintype.card ι) 1 = 1 := by
    rw [← hb]; simp
  have he : a = b := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  refine ⟨hm, ?_⟩
  ext s hs
  have h := (ha (s.indicator 1)).trans (he ▸ (hb (s.indicator 1)).symm)
  change (∫ x, ((fun x : Vec ι => ‖x‖ ^ 2) ⁻¹' s).indicator 1 x ∂standard ι) = _ at h
  rw [integral_indicator_one (hm hs), integral_indicator_one hs] at h
  rw [Measure.map_apply hm hs]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

variable {k : ℕ} (s : Spectrum k)

/-- The coordinates of each eigenspace form a separate block. -/
abbrev Index := Σ i : Fin k, Fin (s.mult i)
abbrev Space := Vec (Index s)
abbrev Blocks := (i : Fin k) → Vec (Fin (s.mult i))
abbrev blockLaw := Measure.pi (fun i : Fin k => standard (Fin (s.mult i)))

theorem card_index : Fintype.card (Index s) = s.n := by
  simp [Index, Fintype.card_sigma, Spectrum.n]

private def flatten (x : Blocks s) (j : Index s) := x j.1 j.2

private theorem flatten_law :
    MeasurePreserving (flatten s) (blockLaw s)
      (Measure.pi fun _ : Index s => gaussianReal 0 1) := by
  have hm : Measurable (flatten s) := measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j.2).comp
      ((coordinates (Fin (s.mult j.1))).measurable.comp (measurable_pi_apply j.1))
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  let T := fun i : Fin k => univ.pi (fun j : Fin (s.mult i) => t ⟨i,j⟩)
  have he : flatten s ⁻¹' univ.pi t =
      univ.pi (fun i => (@WithLp.ofLp 2 (Fin (s.mult i) → ℝ)) ⁻¹' T i) := by
    ext x
    simp [mem_pi, flatten, T, Sigma.forall]
  rw [he, blockLaw, Measure.pi_pi, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  have ht' : MeasurableSet (T i) := MeasurableSet.univ_pi fun j => ht ⟨i,j⟩
  rw [(coordinates _).measure_preimage ht'.nullMeasurableSet]
  exact Measure.pi_pi _ _

variable (b : OrthonormalBasis (Index s) ℝ (Space s))

def R (i : Fin k) (x : Space s) : ℝ := ∑ j : Fin (s.mult i), (b.repr x ⟨i,j⟩)^2

theorem measurable_R (i : Fin k) : Measurable (R s b i) := by
  unfold R
  fun_prop

theorem joint_law :
    (standard (Index s)).map (fun x i => R s b i x) = Measure.pi (fun i => chi (s.mult i)) := by
  let sq := fun (x : Index s → ℝ) (i : Fin k) => ∑ j, (x ⟨i,j⟩)^2
  have hm : Measurable sq := by unfold sq; fun_prop
  have h := (coordinates _).comp (invariant b.repr)
  have he : (standard (Index s)).map (fun x i => R s b i x) =
      ((standard (Index s)).map ((@WithLp.ofLp 2 (Index s → ℝ)) ∘ b.repr)).map sq :=
    (Measure.map_map hm h.measurable).symm
  rw [he, h.map_eq, ← (flatten_law s).map_eq, Measure.map_map hm (flatten_law s).measurable]
  let : ∀ i, IsProbabilityMeasure (chi (s.mult i)) := fun i => chi_prob (s.mult_pos i)
  have hi (i : Fin k) : MeasurePreserving (fun x : Vec (Fin (s.mult i)) => ‖x‖ ^ 2)
      (standard (Fin (s.mult i))) (chi (s.mult i)) := by
    let : NeZero (s.mult i) := ⟨(s.mult_pos i).ne'⟩
    simpa using norm_sq_law (Fin (s.mult i))
  have he' : sq ∘ flatten s = fun x : Blocks s => fun i => ‖x i‖ ^ 2 := by
    funext x i
    simp only [Function.comp_apply, sq, flatten, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [he']
  exact (measurePreserving_pi _ _ hi).map_eq

theorem R_law (i : Fin k) : (standard (Index s)).map (R s b i) = chi (s.mult i) := by
  let : ∀ j, IsProbabilityMeasure (chi (s.mult j)) := fun j => chi_prob (s.mult_pos j)
  have hm := measurable_pi_iff.mpr (measurable_R s b)
  have he := Measure.map_map (μ := standard (Index s)) (measurable_pi_apply i) hm
  rw [joint_law] at he
  refine he.symm.trans ?_
  ext t ht
  rw [Measure.map_apply (measurable_pi_apply i) ht]
  have ha : (fun x : Fin k → ℝ => x i) ⁻¹' t =
      univ.pi (fun j => if j = i then t else univ) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_const]
    constructor
    · intro hx j
      by_cases h : j = i
      · simpa [h] using hx
      · simp [h]
    · intro hx
      simpa using hx i
  rw [ha, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem independent : iIndepFun (R s b) (standard (Index s)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_R s b i).aemeasurable)]
  simp_rw [R_law]
  exact joint_law s b

def X (x : Space s) := ∑ i, R s b i x
def Y (x : Space s) := ∑ i, s.lam i * R s b i x

theorem X_eq (x : Space s) : X s b x = ‖x‖ ^ 2 := by
  conv_rhs => rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  simp only [X, R, Real.norm_eq_abs, sq_abs]

/-- B is given together with its orthonormal eigenbasis, indexed by the spectrum. -/
theorem Y_eq (B : Space s →ₗ[ℝ] Space s)
    (he : ∀ j, B (b j) = s.lam j.1 • b j) (x : Space s) :
    Y s b x = ⟪B x, x⟫_ℝ := by
  rw [show B x = B (∑ j, b.repr x j • b j) by rw [b.sum_repr]]
  rw [map_sum, sum_inner, Fintype.sum_sigma]
  unfold Y R
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, he, real_inner_smul_left, real_inner_smul_left, b.repr_apply_apply]
  ring

def event (x y : ℝ) := {w | X s b w ≤ x ∧ Y s b w ≤ y}

theorem measurable_event (x y : ℝ) : MeasurableSet (event s b x y) := by
  have hx : Measurable (X s b) := Finset.measurable_sum _ fun i _ => measurable_R s b i
  have hy : Measurable (Y s b) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_R s b i)
  exact (measurableSet_le hx measurable_const).inter (measurableSet_le hy measurable_const)

def F (x y : ℝ) := (standard (Index s)).real (event s b x y)
def G (i : Fin k) (x y : ℝ) := ∫ w in event s b x y, R s b i w ∂standard (Index s)

def residual (i : Fin k) (w : Space s) : Weak.Plane :=
  ∑ j ∈ Finset.univ.erase i, R s b j w • ((1, s.lam j) : Weak.Plane)

theorem residual_indep (i : Fin k) :
    IndepFun (residual s b i) (R s b i) (standard (Index s)) := by
  let g := fun j (r : ℝ) => r • ((1, s.lam j) : Weak.Plane)
  have hg (j) : Measurable (g j) := by unfold g; fun_prop
  have h := (independent s b).comp g hg
  have hi := h.indepFun_finsetSum_of_notMem (fun j => (hg j).comp (measurable_R s b j))
    (Finset.notMem_erase i Finset.univ)
  have h' := hi.comp measurable_id measurable_fst
  have he : id ∘ (∑ j ∈ Finset.univ.erase i, g j ∘ R s b j) = residual s b i := by
    funext w
    simp only [Function.comp_apply, id_eq, Finset.sum_apply, residual, g]
  rw [he] at h'
  simpa only [Function.comp_def, g, Prod.smul_fst, smul_eq_mul, mul_one] using h'

theorem residual_add (i : Fin k) (w : Space s) :
    residual s b i w + R s b i w • ((1, s.lam i) : Weak.Plane) = (X s b w, Y s b w) := by
  unfold residual
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  ext <;> simp [X, Y, Prod.fst_sum, Prod.snd_sum, mul_comm]

/-- The derivative fields are definitions. Their regularity is a separate issue. -/
def moments : Moments k where
  F := F s b
  G := G s b
  T i := dx (G s b i)
  S i := dy (G s b i)
  M i := dy (dx (G s b i))

theorem factorized : Weak.Factorized s (moments s b) := by
  have hA (i) : Measurable (residual s b i) := by
    unfold residual
    exact Finset.measurable_sum _ fun j _ => (measurable_R s b j).smul measurable_const
  refine Weak.Factorized.of_indep (residual s b) (R s b) hA (measurable_R s b)
    (residual_indep s b) (R_law s b) ?_ ?_
  · intro i z
    simp_rw [residual_add]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  · intro i z
    simp_rw [residual_add]
    rfl

end HGM.Normal
