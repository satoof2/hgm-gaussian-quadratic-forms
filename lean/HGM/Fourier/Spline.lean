module
public import HGM.Simplex
public import HGM.Direction.Identities

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real HGM.Normal HGM.Normal.Simplex
open scoped ENNReal
namespace HGM.Fourier.Spline

variable {n : ℕ}

def raise (a : E (n+1)) (i : Fin (n+1)) : E (n+1) :=
  fun j => a j + if j = i then 1 else 0

theorem raise_pos {a : E (n+1)} (ha : ∀ j, 0 < a j) (i j : Fin (n+1)) :
    0 < raise a i j := by
  unfold raise
  split <;> linarith [ha j]

theorem weighted_density (a : E (n+1)) (ha : ∀ j, 0 < a j) (i : Fin (n+1))
    (u : E n) (hu : u ∈ simplex) :
    Simplex.density a u * weights u i = a i / (∑ j, a j) * Simplex.density (raise a i) u := by
  have hA := Finset.sum_pos (s := Finset.univ) (fun j _ => ha j) Finset.univ_nonempty
  have hG : 0 < ∏ j, Gamma (a j) :=
    Finset.prod_pos fun j _ => Gamma_pos_of_pos (ha j)
  have hg (j) : Gamma (raise a i j) = Gamma (a j) * (if j = i then a i else 1) := by
    by_cases h : j = i
    · subst j
      simp [raise, Gamma_add_one (ha i).ne', mul_comm]
    · simp [raise, h]
  have hw (j) : weights u j ^ (raise a i j - 1) =
      weights u j ^ (a j - 1) * (if j = i then weights u i else 1) := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, raise, ite_eq_left rfl, show a i + 1 - 1 = a i - 1 + 1 by ring,
        Real.rpow_add (hu i), Real.rpow_one]
    · simp [raise, h]
  have hs : ∑ j, raise a i j = (∑ j, a j) + 1 := by simp [raise, Finset.sum_add_distrib]
  simp only [Simplex.density, hs, Gamma_add_one hA.ne', hg, hw, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have := ha i
  field_simp

private theorem rowSum (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (fun x : E m => ∑ j, x j)
      (Measure.pi fun _ => chi 2) (chi (2*m)) := by
  have h : IsProbabilityMeasure (chi 2) := chi_prob (by decide)
  by_cases h2 : 2 ≤ m
  · let s : Spectrum m := ⟨h2, fun i => (i.val : ℝ)+1, by intro; positivity,
      by intro i j hij; exact add_lt_add_left (Nat.cast_lt.mpr hij) _, fun _ => 2, by simp⟩
    let b := EuclideanSpace.basisFun (Index s) ℝ
    have he : s.n = 2*m := by simp [Spectrum.n, s, Nat.mul_comm]
    refine ⟨by fun_prop, ?_⟩
    change (Measure.pi fun j => chi (s.mult j)).map _ = _
    rw [← joint_law s b, Measure.map_map (by fun_prop) (measurable_pi_iff.mpr (measurable_R s b)),
      ← he]
    exact X_law s b
  · obtain rfl : m = 1 := by omega
    simpa using (measurePreserving_eval (fun _ : Fin 1 => chi 2) 0)

theorem weighted_law (a : E (n+1)) (ha : ∀ j, 0 < a j) (i : Fin (n+1)) :
    (dirichlet a).withDensity (fun w => ENNReal.ofReal (w i)) =
      ENNReal.ofReal (a i / ∑ j, a j) • dirichlet (raise a i) := by
  have hm : Measurable (weights (n := n)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [Simplex.weights] <;> fun_prop
  have hd : Measurable (fun u => ENNReal.ofReal (Simplex.density a u)) := by
    unfold Simplex.density
    fun_prop
  have hA := Finset.sum_pos (s := Finset.univ) (fun j _ => ha j) Finset.univ_nonempty
  ext t ht
  rw [dirichlet_density a ha, dirichlet_density _ (raise_pos ha i), withDensity_apply _ ht,
    setLIntegral_map ht (measurable_pi_apply i).ennreal_ofReal hm,
    smul_apply, Measure.map_apply hm ht, withDensity_apply _ (hm ht),
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    restrict_withDensity (hm ht), lintegral_withDensity_eq_lintegral_mul _ hd
      (show Measurable (fun u => ENNReal.ofReal (Simplex.weights u i)) from
        ((measurable_pi_apply i).comp hm).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem (show MeasurableSet (simplex (n := n)) by
    simp only [simplex, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp hm)))] with u hu
  rw [← ENNReal.ofReal_mul (div_nonneg (ha i).le hA.le), ← weighted_density a ha i u hu,
    mul_comm (Simplex.density a u), ENNReal.ofReal_mul (hu i).le, mul_comm]
  rfl

variable {k N : ℕ} (m : Fin k → ℕ)
abbrev Slots := Σ j, Fin (m j)
def group (e : Slots m ≃ Fin N) (p : E N) (j : Fin k) := ∑ l, p (e ⟨j,l⟩)

theorem grouping (hm : ∀ j, 0 < m j) (e : Slots m ≃ Fin N) :
    (dirichlet (fun _ : Fin N => 1)).map (group m e) = dirichlet (fun j => (m j : ℝ)) := by
  have : IsProbabilityMeasure (chi 2) := chi_prob (by decide)
  have hp : ∀ j, IsProbabilityMeasure (chi (2*m j)) :=
    fun j => chi_prob (Nat.mul_pos (by decide) (hm j))
  let μ := Measure.pi (fun j => Measure.pi fun _ : Fin (m j) => chi 2)
  let flat := fun (x : ∀ j, E (m j)) (a : Slots m) => x a.1 a.2
  have hf : MeasurePreserving flat μ (Measure.pi fun _ : Slots m => chi 2) := by
    have h : Measurable flat := measurable_pi_iff.mpr fun a =>
      (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
    refine ⟨h, (Measure.pi_eq fun t ht => ?_).symm⟩
    rw [Measure.map_apply h (MeasurableSet.univ_pi ht)]
    have he : flat ⁻¹' univ.pi t = univ.pi (fun j => univ.pi (fun l => t ⟨j,l⟩)) := by
      ext x
      simp [mem_pi, flat, Sigma.forall]
    simp only [he, μ, Measure.pi_pi, Fintype.prod_sigma]
  have h := (measurePreserving_piCongrLeft (fun _ : Fin N => chi 2) e).comp hf
  have hr := measurePreserving_pi _ _ (fun j => rowSum (m j) (hm j))
  have hd : (Measure.pi (fun _ : Fin N => chi 2)).map proportions =
      dirichlet (fun _ => 1) := by
    simpa [chi] using proportions_law (fun _ : Fin N => 1) (fun _ => one_pos)
      (by norm_num : (0:ℝ) < 1/2)
  have hd' : (Measure.pi (fun j => chi (2*m j))).map proportions =
      dirichlet (fun j => (m j : ℝ)) := by
    simpa [chi] using proportions_law (fun j => (m j : ℝ)) (fun j => by exact_mod_cast hm j)
      (by norm_num : (0:ℝ) < 1/2)
  have hg : Measurable (group m e) := by unfold group; fun_prop
  rw [← hd, ← hd', ← h.map_eq, ← hr.map_eq, Measure.map_map measurable_proportions h.measurable,
    Measure.map_map hg (measurable_proportions.comp h.measurable),
    Measure.map_map measurable_proportions hr.measurable]
  congr 1
  funext x j
  let y := (Equiv.piCongrLeft (fun _ => ℝ) e) (flat x)
  change (∑ l, y (e ⟨j,l⟩) / ∑ a, y a) = (∑ l, x j l) / ∑ r, ∑ l, x r l
  rw [← e.sum_comp y, Fintype.sum_sigma, ← Finset.sum_div]
  simp only [y, Equiv.piCongrLeft_apply_apply, flat]

theorem uniform (u : E n) :
    Simplex.density (fun _ => 1) u = n.factorial := by
  simp [Simplex.density, Gamma_nat_eq_factorial]

theorem mass (a : E (n+1)) (ha : ∀ j, 0 < a j) (i : Fin (n+1)) :
    ((dirichlet a).withDensity (fun w => ENNReal.ofReal (w i))).real univ =
      a i / ∑ j, a j := by
  have := dirichlet_prob _ (raise_pos ha i)
  have hA := Finset.sum_pos (s := Finset.univ) (fun j _ => ha j) Finset.univ_nonempty
  simp [measureReal_def, weighted_law a ha, ENNReal.toReal_ofReal (div_nonneg (ha i).le hA.le)]



def project (t : E N) (p : E N) := ∑ r, t r * p r
def law (t : E N) := (dirichlet (fun _ : Fin N => 1)).map (project t)

/-- Geometric B-spline of degree N-2. Repeated knots are separate slots.
At a nonsmooth cut Lean's total derivative returns zero. -/
def basis (t : E N) (width z : ℝ) :=
  width / ((N:ℝ)-1) * deriv (fun x => (law t).real (Iic x)) z

variable (s : Spectrum (n+1)) (i : Fin (n+1))
def width := s.lam (Fin.last n) - s.lam 0
theorem width_pos : 0 < width s := by
  apply sub_pos.mpr
  apply s.ordered
  have := s.two_le
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]
  omega

variable (a : Fin (n+1) → ℕ)
def counts (j : Fin (n+1)) := a j + if j = i then 1 else 0
variable (e : Slots (counts i a) ≃ Fin N)
def knots (r : Fin N) := s.lam (e.symm r).1

include e in
theorem length_eq : N = (∑ j, a j) + 1 := by
  have h := Fintype.card_congr e
  unfold Slots at h
  rw [Fintype.card_sigma] at h
  rw [Fintype.card_fin] at h
  rw [← h]
  trans ∑ j, counts i a j
  · exact Finset.sum_congr rfl fun j _ => Fintype.card_fin _
  simp [counts, Finset.sum_add_distrib]

theorem projected (ha : ∀ j, shape s j = (a j : ℝ)) :
    weightedDir s i = ENNReal.ofReal (shape s i / ∑ j, shape s j) • law (knots s i a e) := by
  have hp (j) : 0 < counts i a j := by
    have h := shape_pos s j
    rw [ha j] at h
    exact Nat.add_pos_left (by exact_mod_cast h) _
  have he : raise (shape s) i = fun j => (counts i a j : ℝ) := by
    funext j
    simp [raise, counts, ha, apply_ite Nat.cast]
  have hg : Measurable (group _ e) := by unfold group; fun_prop
  rw [weightedDir, weighted_law _ (shape_pos s), Measure.map_smul _ (measurable_Z s).aemeasurable,
    he, ← grouping _ hp e, Measure.map_map (measurable_Z s) hg, law]
  have hz : Z s ∘ group _ e = project (knots s i a e) := by
    funext p
    unfold project
    rw [← e.sum_comp, Fintype.sum_sigma]
    simp [Function.comp, Z, group, knots, Finset.mul_sum]
  rw [hz]

theorem coefficient (ha : ∀ j, shape s j = (a j : ℝ)) (z : ℝ) :
    deriv (cumulative s i) z = shape s i / width s * basis (knots s i a e) (width s) z := by
  have hA := Finset.sum_pos (s := Finset.univ) (fun j _ => shape_pos s j) Finset.univ_nonempty
  have hc : cumulative s i = fun x => shape s i / (∑ j, shape s j) *
      (law (knots s i a e)).real (Iic x) := by
    funext x
    have hm : cumulative s i x = (weightedDir s i).real (Iic x) := by
      simpa only [cumulative, g, smul_eq_mul, mul_one, setIntegral_const] using
        (setIntegral_rnDeriv_smul (f := fun _ => (1:ℝ)) (weightedDir_ac s i) measurableSet_Iic)
    rw [hm, projected s i a e ha]
    simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (shape_pos s i).le hA.le)]
  have hN : (N:ℝ)-1 = ∑ j, shape s j := by simp [length_eq i a e, ha]
  rw [hc, deriv_const_mul_field, basis, hN]
  have := width_pos s
  field_simp

theorem density_ae (ha : ∀ j, shape s j = (a j : ℝ)) :
    g s i =ᵐ[volume] fun z => shape s i / width s * basis (knots s i a e) (width s) z :=
  (cumulative_ae s i).symm.trans (Filter.Eventually.of_forall (coefficient s i a e ha))

open Direction Filter
open scoped Topology

theorem outside (ha : ∀ j, shape s j = (a j : ℝ)) (z : ℝ) (hz : z ∉ band s) :
    basis (knots s i a e) (width s) z = 0 := by
  have hc : cumulative s i =ᶠ[𝓝 z] fun _ => cumulative s i z := by
    have hh : ∀ᶠ x in 𝓝 z, ∀ t ∈ band s, t ≤ x ↔ t ≤ z := by
      by_cases h : z < lo s
      · filter_upwards [gt_mem_nhds h] with x hx t ht
        exact iff_of_false (not_le.mpr (hx.trans_le ht.1)) (not_le.mpr (h.trans_le ht.1))
      · have h' : hi s < z := lt_of_not_ge fun le => hz ⟨le_of_not_gt h, le⟩
        filter_upwards [lt_mem_nhds h'] with x hx t ht
        exact iff_of_true (ht.2.trans hx.le) (ht.2.trans h'.le)
    filter_upwards [hh] with x hx
    rw [cumulative, cumulative, g_density s i measurableSet_Iic, g_density s i measurableSet_Iic]
    apply setIntegral_congr_set
    filter_upwards [Z_mem s] with w hw
    exact hx _ hw
  have h := hc.deriv_eq
  rw [coefficient s i a e ha, deriv_const] at h
  exact (mul_eq_zero.mp h).resolve_left (div_pos (shape_pos s i) (width_pos s)).ne'

theorem off_knots (ha : ∀ j, shape s j = (a j : ℝ)) (z : ℝ) (hz : ∀ j, s.lam j ≠ z) :
    HasDerivAt (cumulative s i) (shape s i / width s * basis (knots s i a e) (width s) z) z := by
  rw [← coefficient s i a e ha]
  exact (cumulative_diff s (EuclideanSpace.basisFun (Index s) ℝ) i
    (sub_ne_zero.mpr (hz i))).hasDerivAt

theorem integral_reference (ha : ∀ j, shape s j = (a j : ℝ)) :
    (∫ z, shape s i / width s * basis (knots s i a e) (width s) z) =
      shape s i / ∑ j, shape s j := by
  rw [← integral_congr_ae (density_ae s i a e ha), ← mass _ (shape_pos s) i]
  have hm : (∫ z, g s i z) = (weightedDir s i).real univ := by
    simpa only [g, smul_eq_mul, mul_one, setIntegral_const, setIntegral_univ] using
      (setIntegral_rnDeriv_smul (f := fun _ => (1:ℝ)) (weightedDir_ac s i) MeasurableSet.univ)
  rw [hm, weightedDir, measureReal_def, Measure.map_apply (measurable_Z s) MeasurableSet.univ,
    preimage_univ]
  rfl

def tent (u : ℝ) := max (1 - |u|) 0
def contrast (p : E 3) := p 2 - p 0

theorem triangle :
    (dirichlet (fun _ : Fin 3 => 1)).map contrast =
      volume.withDensity (fun u => ENNReal.ofReal (tent u)) := by
  have hm : Measurable (Simplex.weights (n := 2)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [Simplex.weights] <;> fun_prop
  have hc : Measurable contrast := by unfold contrast; fun_prop
  ext t ht
  let S : Set (ℝ × ℝ) := {p | p.1 + (2*p.2-1) ∈ t ∧
    0 < 1 - (p.1+p.2) ∧ 0 < p.1 ∧ 0 < p.2}
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ t ∧ p.2 ∈ Ioo (max p.1 0) ((1+p.1)/2)}
  have hs : MeasurableSet S := by
    simp only [S, ofPred_and]
    exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 + (2*p.2-1))) ht).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd)))
  have hT : MeasurableSet T := by
    simp only [T, mem_Ioo, ofPred_and]
    exact (measurable_fst ht).inter ((measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop)))
  have hv : volume S = volume T := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs, Measure.prod_apply_symm hT]
    apply lintegral_congr
    intro y
    rw [← (measurePreserving_add_right volume (2*y-1)).measure_preimage
      (hT.preimage (show Measurable (fun x : ℝ => (x,y)) by fun_prop)).nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_preimage, S, T, mem_ofPred_eq, mem_Ioo, max_lt_iff]
    constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩ <;> grind
  have he : (contrast ∘ Simplex.weights) ⁻¹' t ∩ simplex =
      (MeasurableEquiv.finTwoArrow : E 2 ≃ᵐ ℝ × ℝ) ⁻¹' S := by
    ext p
    change (contrast (Simplex.weights p) ∈ t ∧ ∀ j, 0 < Simplex.weights p j) ↔ (p 0, p 1) ∈ S
    change (p 1 - (1 - ∑ j, p j) ∈ t ∧ ∀ j, 0 < Simplex.weights p j) ↔ _
    simp [Simplex.weights, Fin.forall_fin_succ, Fin.sum_univ_two, S]
    ring_nf
    simp
  rw [dirichlet_density _ (fun _ => one_pos), Measure.map_map hc hm,
    Measure.map_apply (hc.comp hm) ht, withDensity_apply _ ((hc.comp hm) ht),
    Measure.restrict_restrict ((hc.comp hm) ht), he, withDensity_apply _ ht]
  simp only [uniform, lintegral_const, Measure.restrict_apply_univ,
    (volume_preserving_finTwoArrow ℝ).measure_preimage hs.nullMeasurableSet, hv]
  rw [Measure.volume_eq_prod, Measure.prod_apply hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator ht]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ t
  · have h : Prod.mk x ⁻¹' T = Ioo (max x 0) ((1+x)/2) := by ext; simp [T,hx]
    rw [h, Real.volume_Ioo, indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity), tent,
      ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (1 - |x|) from bot_le)]
    congr 1
    norm_num [Nat.factorial]
    cases le_total 0 x with
    | inl hp => rw [max_eq_left hp, abs_of_nonneg hp]; ring
    | inr hn => rw [max_eq_right hn, abs_of_nonpos hn]; ring
  · simp [T, hx, indicator_of_notMem]




theorem beta_check (b : E 2) (p : E 1) :
    Simplex.density b p =
      Gamma (b 0 + b 1) / (Gamma (b 0) * Gamma (b 1)) *
        ((1-p 0) ^ (b 0-1) * p 0 ^ (b 1-1)) := by
  simp [Simplex.density, Simplex.weights, Fin.sum_univ_two, Fin.prod_univ_two]

theorem beta_project (l : E 2) (p : E 1) :
    project l (Simplex.weights p) = l 0 + (l 1 - l 0) * p 0 := by
  simp [project, Simplex.weights, Fin.sum_univ_two]
  ring

end HGM.Fourier.Spline
