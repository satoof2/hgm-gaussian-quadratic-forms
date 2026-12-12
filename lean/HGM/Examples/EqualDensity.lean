module
public import Mathlib.MeasureTheory.Integral.Indicator
public import HGM.Simplex
public import Mathlib.MeasureTheory.Function.JacobianOneDim
@[expose] public section
noncomputable section
open MeasureTheory Set Real HGM.Normal HGM.Normal.Simplex Filter Topology
open scoped ENNReal
namespace HGM.EqualDensity

def kernel (m θ : ℝ) := (√(1 - m * sin θ ^ 2))⁻¹
def K (m : ℝ) := ∫ θ in Ioo 0 (π/2), kernel m θ
def formula (s : ℝ) := K ((1-s)/(1+s)) / (π * √(1+s))
def g (u : ℝ) := if |u| < 1 then formula |u| else 0

theorem even_g (u : ℝ) : g (-u) = g u := by simp [g]

def integrand (s c : ℝ) := 1 / (π * √((1-s-c^2)*(1+s-c^2)))

theorem sin_sub {s : ℝ} (hs : 0 ≤ s) (hl : s < 1) :
    (∫ c in Ioo 0 (√(1-s)), integrand s c) = formula s := by
  let f := fun θ => √(1-s) * sin θ
  have hp : 0 < √(1-s) := by positivity
  have hm : StrictMonoOn f (Icc 0 (π/2)) := by
    intro a ha b hb hab
    exact mul_lt_mul_of_pos_left (strictMonoOn_sin
      ⟨by linarith [ha.1, pi_pos], ha.2⟩ ⟨by linarith [hb.1, pi_pos], hb.2⟩ hab) hp
  have hi := ContinuousOn.image_Ioo_of_strictMonoOn (by positivity : (0:ℝ) ≤ π/2)
    (show ContinuousOn f _ from (by unfold f; fun_prop)) hm
  simp [f] at hi
  have hd (θ : ℝ) (_ : θ ∈ Ioo 0 (π/2)) :
      HasDerivWithinAt f (√(1-s) * cos θ) (Ioo 0 (π/2)) θ :=
    ((hasDerivAt_sin θ).const_mul _).hasDerivWithinAt
  rw [← hi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (hm.injOn.mono Ioo_subset_Icc_self), formula, K, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hc := cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
  have he : (1-s-f θ^2)*(1+s-f θ^2) =
      (√(1-s)*cos θ)^2 * ((1+s)*(1-(1-s)/(1+s)*sin θ^2)) := by
    unfold f
    rw [mul_pow, mul_pow, sq_sqrt (by linarith), show cos θ ^ 2 = 1 - sin θ ^ 2 by
      linarith [sin_sq_add_cos_sq θ]]
    field_simp
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by positivity), integrand, he, sqrt_mul (sq_nonneg _),
    sqrt_sq (by positivity), sqrt_mul (by positivity), kernel]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

def α : E 3 := fun _ => 1/2
def D (p : E 3) := p 2 - p 0
def sectionD (u y : ℝ) : ℝ≥0∞ :=
  if 0 < y ∧ y < 1-|u| then
    ENNReal.ofReal (1 / (2*π*√y*√((1-y)^2-u^2))) else 0

def raw (u : ℝ) := ∫⁻ y, sectionD u y

theorem raw_value (u : ℝ) : (raw u).toReal = g u := by
  rw [raw, g]
  split_ifs with hu
  · have h : 0 < 1-|u| := by linarith
    have hm : StrictMonoOn (fun c : ℝ => c^2) (Icc 0 (√(1-|u|))) :=
      fun _ ha _ _ hab => pow_lt_pow_left₀ hab ha.1 (by decide)
    have hi := ContinuousOn.image_Ioo_of_strictMonoOn (sqrt_nonneg _)
      (show ContinuousOn (fun c : ℝ => c^2) _ from by fun_prop) hm
    simp [sq_sqrt h.le] at hi
    have hd (c : ℝ) (_ : c ∈ Ioo 0 (√(1-|u|))) :
        HasDerivWithinAt (fun c : ℝ => c^2) (2*c) (Ioo 0 (√(1-|u|))) c := by
      simpa [Pi.pow_def] using ((hasDerivAt_id' c).pow 2).hasDerivWithinAt (s := Ioo 0 (√(1-|u|)))
    rw [← setLIntegral_eq_of_support_subset (show Function.support (sectionD u) ⊆ Ioo 0 (1-|u|) from by
      intro y hy; by_contra hn; exact hy (ite_eq_right hn)),
      ← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd
        (hm.injOn.mono Ioo_subset_Icc_self), ← sin_sub (abs_nonneg u) hu,
      integral_eq_lintegral_of_nonneg_ae (by filter_upwards with c; unfold integrand; positivity)
        (by apply Measurable.aestronglyMeasurable; unfold integrand; fun_prop)]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro c hc
    have hc0 := hc.1
    have hc1 : c^2 < 1-|u| := by
      nlinarith [hc.2, sq_sqrt h.le]
    dsimp only
    rw [sectionD, ite_eq_left ⟨by positivity,hc1⟩, sqrt_sq hc0.le,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), integrand,
      show (1-|u|-c^2)*(1+|u|-c^2) = (1-c^2)^2-u^2 by
        nlinarith [sq_abs u]]
    congr 1
    field_simp
  · simp [sectionD, show ∀ y : ℝ, ¬ (0 < y ∧ y < 1-|u|) by intro y h; linarith [h.1,h.2]]

def face (y x : ℝ) := (MeasurableEquiv.finTwoArrow : E 2 ≃ᵐ ℝ × ℝ).symm (y,x)

theorem section_change (u y : ℝ) :
    let x := (1-y+u)/2
    ENNReal.ofReal |(1:ℝ)/2| *
      simplex.indicator (fun p : E 2 => ENNReal.ofReal (density α p)) (face y x) =
      sectionD u y := by
  intro x
  have he : face y x ∈ simplex ↔ 0 < y ∧ y < 1-|u| := by
    simp only [simplex, mem_ofPred_eq, Fin.forall_fin_succ, weights, Fin.sum_univ_two]
    change (0 < 1-(y+x) ∧ 0 < y ∧ 0 < x ∧ _) ↔ _
    simp [x, abs_lt, show y < 1-|u| ↔ |u| < 1-y by constructor <;> intro <;> linarith]
    grind
  rw [sectionD]
  split_ifs with h
  · rw [indicator_of_mem (he.mpr h), ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have hy := h.1
    have hu := abs_lt.mp (show |u| < 1-y by linarith [h.2])
    have hx : 0 < x := by unfold x; linarith
    have hz : 0 < 1-(y+x) := by unfold x; linarith
    have hr (a : ℝ) (ha : 0 < a) : a ^ ((1:ℝ)/2-1) = (√a)⁻¹ := by
      rw [show (1:ℝ)/2-1 = -(1/2) by norm_num, rpow_neg ha.le, sqrt_eq_rpow]
    unfold density α
    rw [Fin.sum_univ_succ, Fin.sum_univ_two, Fin.prod_univ_succ, Fin.prod_univ_two,
      Fin.prod_univ_succ, Fin.prod_univ_two]
    simp only [weights, Fin.sum_univ_two, Fin.cons_zero, Fin.cons_succ, add_halves,
      Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_one_half_eq]
    change |(1:ℝ)/2| * (_ * ((1-(y+x)) ^ ((1:ℝ)/2-1) * (y ^ ((1:ℝ)/2-1) * x ^ ((1:ℝ)/2-1)))) = _
    rw [hr _ hz, hr _ hy, hr _ hx, abs_of_pos (by norm_num),
      show (1-y)^2-u^2 = 2^2 * ((1-(y+x))*x) by unfold x; ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num), sqrt_mul hz.le]
    field_simp
    nlinarith [sq_sqrt pi_pos.le]
  · rw [indicator_of_notMem (mt he.mp h), mul_zero]

theorem measurable_section : Measurable (Function.uncurry sectionD) := by
  unfold Function.uncurry sectionD
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  · fun_prop
  · fun_prop

theorem projection : (dirichlet α).map D = volume.withDensity raw := by
  have mw : Measurable (weights (n := 2)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [weights] <;> fun_prop
  have md : Measurable D := by unfold D; fun_prop
  have ms : MeasurableSet (simplex (n := 2)) := by
    simp only [simplex, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp mw)
  let w := simplex.indicator (fun p : E 2 => ENNReal.ofReal (density α p))
  have hw : Measurable w := by
    apply Measurable.indicator _ ms
    unfold density
    fun_prop
  ext t ht
  let F := ((D ∘ weights) ⁻¹' t).indicator w
  have hf : Measurable F := hw.indicator ((md.comp mw) ht)
  let e := (MeasurableEquiv.finTwoArrow : E 2 ≃ᵐ ℝ × ℝ)
  have he := (MeasurePreserving.symm e (volume_preserving_finTwoArrow ℝ)).lintegral_comp_emb
    e.symm.measurableEmbedding F
  rw [dirichlet_density _ (fun _ => by unfold α; norm_num), Measure.map_map md mw,
    Measure.map_apply (md.comp mw) ht, withDensity_apply _ ((md.comp mw) ht),
    withDensity_apply _ ht, ← lintegral_indicator ((md.comp mw) ht),
    ← lintegral_indicator ms, indicator_indicator, inter_comm, ← indicator_indicator, ← he, Measure.volume_eq_prod,
    lintegral_prod (fun a => F (e.symm a)) (hf.comp e.symm.measurable).aemeasurable]
  let G := fun u y : ℝ => t.indicator (fun v => sectionD v y) u
  have mg : Measurable (Function.uncurry G) :=
    measurable_section.indicator (measurable_fst ht)
  have hg : (∫⁻ u in t, raw u) = ∫⁻ u, ∫⁻ y, G u y := by
    rw [← lintegral_indicator ht]
    apply lintegral_congr
    intro u
    by_cases h : u ∈ t <;> simp [G,raw,h]
  rw [hg, lintegral_lintegral_swap mg.aemeasurable]
  apply lintegral_congr
  intro y
  let f := fun u : ℝ => (1-y+u)/2
  have hd (u : ℝ) (_ : u ∈ (univ : Set ℝ)) :
      HasDerivWithinAt f (1/2) univ u := by
    simpa [f] using (((hasDerivAt_id' u).const_add (1-y)).div_const 2).hasDerivWithinAt
      (s := univ)
  have hinj : InjOn f univ := by unfold f; intro a _ b _ h; linarith
  have sur : f '' univ = univ := by
    ext x
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact ⟨2*x-1+y, by unfold f; ring⟩
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj
    (fun x => F (face y x))
  rw [sur, Measure.restrict_univ] at hc
  refine hc.trans ?_
  apply lintegral_congr
  intro u
  have h : (D ∘ weights) (face y (f u)) = u := by
    change f u - (1-∑ i, face y (f u) i) = u
    rw [Fin.sum_univ_two]
    change f u - (1-(y+f u)) = u
    unfold f
    ring
  by_cases hu : u ∈ t
  · exact (congrArg (ENNReal.ofReal |(1:ℝ)/2| * ·)
      (indicator_of_mem (show face y (f u) ∈ (D ∘ weights) ⁻¹' t by rw [mem_preimage,h]; exact hu) w)).trans
        ((section_change u y).trans (indicator_of_mem hu (fun v => sectionD v y)).symm)
  · simp only [Function.comp_apply] at h
    simp [F,G,h,hu]

def law := (dirichlet α).map D

instance : IsProbabilityMeasure law := by
  let := dirichlet_prob α (fun _ => by unfold α; norm_num)
  constructor
  rw [law, Measure.map_apply (show Measurable D by unfold D; fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem density_law : law = volume.withDensity (fun u => ENNReal.ofReal (g u)) := by
  rw [law, projection]
  apply withDensity_congr_ae
  have h : ∫⁻ u, raw u ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← projection]
    exact measure_ne_top law _
  filter_upwards [ae_lt_top (show Measurable raw from
    measurable_section.lintegral_prod_right) h] with u hu
  rw [← raw_value, ENNReal.ofReal_toReal hu.ne]

theorem symmetric : law.map Neg.neg = law := by
  ext t ht
  rw [density_law, Measure.map_apply measurable_neg ht, withDensity_apply _ (measurable_neg ht),
    withDensity_apply _ ht]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun u => ENNReal.ofReal (g u)) t
  simpa only [even_g] using h

theorem tail : Tendsto (fun s => law (Ioi s)) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have h : law (Iio 0) = law (Ioi 0) := by
    conv_rhs => rw [← symmetric, Measure.map_apply measurable_neg measurableSet_Ioi]
    simp
  have hn : law {0} = 0 := by
    rw [density_law]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  have hh : law (Ioi 0) = 1/2 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by simp), two_mul]
    calc
      _ = law (Iio 0) + law (Ici 0) := by
        rw [← Ioi_union_left, measure_union (by simp [disjoint_left]; grind) (measurableSet_singleton _),
          hn, add_zero, h]
      _ = 1 := by rw [← measure_union (by simp [disjoint_left]) measurableSet_Ici,
        Iio_union_Ici, measure_univ]
  rw [← hh]
  apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ _ (fun _ => measurableSet_Ioi)
  intro x
  by_cases hx : 0 < x
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with s hs
    exact iff_of_true hs hx
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (not_lt.mpr (le_trans (le_of_not_gt hx) (le_of_lt hs))) hx
def model : Spectrum 3 where
  two_le := by decide
  lam i := (i.val : ℝ) + 1
  pos _ := by positivity
  ordered := by
    intro i j h
    exact add_lt_add_left (by exact_mod_cast (show i.val < j.val from h)) _
  mult _ := 1
  mult_pos _ := one_pos

variable (b : OrthonormalBasis (Index model) ℝ (Space model))

def direction (x : Space model) (i : Fin 3) := b.repr x ⟨i,⟨0,one_pos⟩⟩ / ‖x‖

theorem direction_sq (x : Space model) (i : Fin 3) :
    direction b x i ^ 2 = W model b x i := by
  rw [direction, div_pow, W, X_eq, R]
  change _ = (∑ j : Fin 1, (b.repr x ⟨i,j⟩)^2) / _
  rw [Fin.sum_univ_one]
  rfl

theorem direction_law :
    (standard (Index model)).map (fun x => direction b x 2 ^ 2 - direction b x 0 ^ 2) =
      volume.withDensity (fun u => ENNReal.ofReal (g u)) := by
  simp_rw [direction_sq]
  change (standard (Index model)).map (D ∘ W model b) = _
  rw [← Measure.map_map (show Measurable D by unfold D; fun_prop) (measurable_W model b),
    W_law, show shape model = α by ext; simp [shape,model,α]]
  exact density_law

theorem ratio (x : Space model) (hx : 0 < X model b x) :
    Y model b x / X model b x = 2 + (direction b x 2 ^ 2 - direction b x 0 ^ 2) := by
  rw [direction_sq, direction_sq, W, W, Y, Fin.sum_univ_succ, Fin.sum_univ_two]
  field_simp
  unfold X
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  norm_num [model,Fin.val_succ]
  ring
end HGM.EqualDensity
