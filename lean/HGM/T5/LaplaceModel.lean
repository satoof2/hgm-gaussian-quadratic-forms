module

public import HGM.T5.Laplace
public import HGM.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

namespace HGM.T5.LaplaceModel
open Laplace

variable {k : ℕ} (p : Spectrum k) (b : OrthonormalBasis (Normal.Index p) ℝ (Normal.Space p))

def sample (z : Normal.Space p) : V k := fun i => Normal.R p b i z

theorem measurable_sample : Measurable (sample p b) :=
  measurable_pi_iff.mpr (Normal.measurable_R p b)

def pair (z : Normal.Space p) : P := (Normal.X p b z, Normal.Y p b z)

theorem measurable_pair : Measurable (pair p b) := by
  have hm := Normal.measurable_R p b
  unfold pair Normal.X Normal.Y
  fun_prop

/-- The law of (X,Y), whose CDF is Normal.F. -/
def f : Measure P := (Normal.standard (Normal.Index p)).map (pair p b)

/-- Push forward after weighting the Gaussian measure by the block energy. -/
def Mᵢ (i : Fin k) : Measure P :=
  ((Normal.standard (Normal.Index p)).withDensity
    (fun z => ENNReal.ofReal (Normal.R p b i z))).map (pair p b)

def hat (μ : Measure P) (s t : ℝ) := ∫ q, K s t q.1 q.2 ∂μ

theorem hat_f_sample (s t : ℝ) :
    hat (f p b) s t = ∫ z, K s t (Normal.X p b z) (Normal.Y p b z)
      ∂Normal.standard (Normal.Index p) := by
  unfold hat f
  rw [integral_map (measurable_pair p b).aemeasurable
    (show Continuous (fun q : P => K s t q.1 q.2) by unfold K; fun_prop).aestronglyMeasurable]
  rfl

theorem hat_M_sample (i : Fin k) (s t : ℝ) :
    hat (Mᵢ p b i) s t = ∫ z, Normal.R p b i z * K s t (Normal.X p b z) (Normal.Y p b z)
      ∂Normal.standard (Normal.Index p) := by
  unfold hat Mᵢ
  rw [integral_map (measurable_pair p b).aemeasurable
    (show Continuous (fun q : P => K s t q.1 q.2) by unfold K; fun_prop).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (Normal.measurable_R p b i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (show 0 ≤ Normal.R p b i z by unfold Normal.R; positivity)]
  rfl

private theorem pdf_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ Laplace.pdf a x := by
  by_cases hx : 0 < x
  · rw [Laplace.pdf, indicator_of_mem (mem_Ioi.mpr hx)]
    have := Gamma_pos_of_pos ha
    positivity
  · simp [Laplace.pdf, hx]

private theorem pdf_integral {a : ℝ} (ha : 0 < a) : ∫ x, Laplace.pdf a x = 1 := by
  simpa using gammaTilt ha (le_refl 0)

private theorem pdf_integrable {a : ℝ} (ha : 0 < a) : Integrable (Laplace.pdf a) := by
  by_contra hn
  exact one_ne_zero ((pdf_integral ha).symm.trans (integral_undef hn))

theorem chi_density (i : Fin k) :
    Normal.chi (p.mult i) =
      volume.withDensity (fun x => ENNReal.ofReal (Laplace.pdf (Normal.shape p i) x)) := by
  apply withDensity_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [gammaPDF, gammaPDFReal, Laplace.pdf, h.not_ge, h.not_gt]
  · rw [Laplace.pdf, indicator_of_mem (mem_Ioi.mpr h), gammaPDF, gammaPDFReal, ite_eq_left h.le]
    unfold Normal.shape
    rw [mul_assoc, one_div_mul_eq_div]

theorem joint_density :
    (Normal.standard (Normal.Index p)).map (sample p b) =
      volume.withDensity (fun x => ENNReal.ofReal (law (Normal.shape p) x)) := by
  let a := Normal.shape p
  have ha := Normal.shape_pos p
  have hi : Integrable (law a) := by
    by_contra hn
    have h := integral_undef hn
    unfold law at h
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
      (fun i => Laplace.pdf (a i))] at h
    simp [a, pdf_integral (ha _)] at h
  let : ∀ i, IsProbabilityMeasure (Normal.chi (p.mult i)) := fun i => Normal.chi_prob (p.mult_pos i)
  unfold sample
  rw [Normal.joint_law]
  refine Measure.pi_eq fun u hu => ?_
  have hU := MeasurableSet.univ_pi hu
  rw [withDensity_apply _ hU, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => pdf_nonneg (ha i) (x i)),
    ← integral_indicator hU]
  have e : (univ.pi u).indicator (law a) =
      fun x => ∏ i, (u i).indicator (Laplace.pdf (a i)) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ u i
    · rw [indicator_of_mem (by simpa [mem_pi] using hx)]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i) _).symm
    · rw [indicator_of_notMem (by simpa [mem_pi] using hx)]
      push Not at hx
      obtain ⟨i, hi'⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _)).symm
  rw [e, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun i => (u i).indicator (Laplace.pdf (a i)))]
  simp_rw [integral_indicator (hu _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (pdf_nonneg (ha i)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [chi_density, withDensity_apply _ (hu i)]
  exact ofReal_integral_eq_lintegral_ofReal (pdf_integrable (ha i)).integrableOn
    (ae_of_all _ (pdf_nonneg (ha i)))

theorem sample_transform (w : V k → ℝ) (hw : Measurable w) (s t : ℝ) :
    (∫ z, w (sample p b z) * K s t (Normal.X p b z) (Normal.Y p b z)
      ∂Normal.standard (Normal.Index p)) =
      transform (Normal.shape p) p.lam s t w := by
  let g := fun x : V k => w x * K s t (X x) (Y p.lam x)
  have hg : Measurable g := by unfold g K X Y; fun_prop
  have hd : Measurable (law (Normal.shape p)) := by
    refine Finset.measurable_prod _ fun i _ => Measurable.comp ?_ (measurable_pi_apply i)
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  change (∫ z, g (sample p b z) ∂Normal.standard (Normal.Index p)) = _
  rw [← integral_map (measurable_sample p b).aemeasurable hg.aestronglyMeasurable,
    joint_density, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold transform
  apply integral_congr_ae
  filter_upwards with x
  have hn : 0 ≤ law (Normal.shape p) x :=
    Finset.prod_nonneg fun i _ => pdf_nonneg (Normal.shape_pos p i) _
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
  unfold g
  ring

theorem hat_f_transform (s t : ℝ) :
    hat (f p b) s t = transform (Normal.shape p) p.lam s t (fun _ => 1) := by
  rw [hat_f_sample]
  simpa only [one_mul] using sample_transform p b (fun _ => 1) measurable_const s t

theorem hat_M_transform (i : Fin k) (s t : ℝ) :
    hat (Mᵢ p b i) s t = transform (Normal.shape p) p.lam s t (fun x => x i) := by
  rw [hat_M_sample]
  exact sample_transform p b _ (measurable_pi_apply i) s t

variable {s t : ℝ}

theorem hat_f (hs : 0 < s) (ht : 0 < t) :
    hat (f p b) s t = F (Normal.shape p) p.lam s t := by
  rw [hat_f_transform]
  exact transformF (Normal.shape_pos p) (fun i => (p.pos i).le) hs.le ht.le

theorem hat_M (i : Fin k) (hs : 0 < s) (ht : 0 < t) :
    hat (Mᵢ p b i) s t = M (Normal.shape p) p.lam i s t := by
  rw [hat_M_transform]
  exact transformM (Normal.shape_pos p) (fun j => (p.pos j).le) hs.le ht.le i

private theorem partial_eq {g h : ℝ → ℝ → ℝ}
    (e : ∀ {u v : ℝ}, 0 < u → 0 < v → g u v = h u v) (hs : 0 < s) (ht : 0 < t) :
    deriv (fun r => g r t) s = deriv (fun r => h r t) s ∧
    deriv (g s) t = deriv (h s) t := by
  constructor
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds hs] with r hr using e hr ht
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds ht] with r hr using e hs hr

/-- The five GD2 identities for the transforms of the Gaussian pushforwards.
Only the open positive quadrant is needed for the derivative comparisons. -/
theorem check_model (hs : 0 < s) (ht : 0 < t) :
    let a := Normal.shape p
    let l := p.lam
    let g := hat (f p b)
    let m := fun i => hat (Mᵢ p b i)
    let A := ∑ j, a j;
    -deriv (fun r => g r t) s - (∑ j, m j s t) = 0 ∧
    -deriv (g s) t - (∑ j, l j * m j s t) = 0 ∧
    ∀ i,
      let ds := deriv (fun r => m i r t) s
      let dt := deriv (m i s) t
      let v := m i s t;
      (s + l i*t)*v - (a i*g s t - v/2) = 0 ∧
      -(2*v + s*ds + t*dt) - ((A-1)*v + ds/2) = 0 ∧
      -l i*t*ds + (v + t*dt) - (a i*(∑ j, m j s t) - (A-1)*v) = 0 := by
  have hf := partial_eq (hat_f p b) hs ht
  have hm (i) := partial_eq (hat_M p b i) hs ht
  simp only [hf.1, hf.2, (hm _).1, (hm _).2, hat_f p b hs ht, hat_M p b _ hs ht]
  exact checkAll (Normal.shape p) (fun i => (p.pos i).le) hs ht

end HGM.T5.LaplaceModel
