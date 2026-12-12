module
public import HGM.Examples.ThreeDensity
public import HGM.Fourier.InitialState

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter HGM.Normal HGM.Normal.Simplex
open scoped ENNReal Topology
namespace HGM.Reference.Angular
set_option maxHeartbeats 1200000
abbrev Mult := Fin 3 → ℕ
def α (n : Mult) (i : Fin 3) : ℝ := n i / 2
def normC (n : Mult) := Gamma (∑ j, α n j) / ∏ j, Gamma (α n j)
def w (d L r t : ℝ) := (d-r)/d + r*(1/d-1/L)*cos t^2
def frac (d L r t : ℝ) : E 3 := ![w d L r t,r/d*sin t^2,r/L*cos t^2]
def scale (n : Mult) (d L r : ℝ) := 2*normC n*(r/d)^α n 1*(r/L)^(α n 2-1)/L
/-- With half-integer shapes the two angular exponents are natural numbers. -/
def term (n : Mult) (i : Fin 3) (d L r t : ℝ) :=
  scale n d L r * (frac d L r t i * w d L r t ^ (α n 0-1) *
    sin t ^ (n 1-1) * cos t ^ (n 2-1))
def ang (n : Mult) (i : Fin 3) (d L r : ℝ) :=
  ∫ t in Icc 0 (π/2), term n i d L r t

variable (n : Mult) (i : Fin 3) {d L r : ℝ}

theorem wpos (hr : 0 < r) (hd : r < d) (hl : d < L) (t : ℝ) : 0 < w d L r t := by
  have h := hr.trans hd
  have hh := one_div_lt_one_div_of_lt h hl
  unfold w
  positivity

theorem term_cont (hr : 0 < r) (hd : r < d) (hl : d < L) (t : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ => term n i d L x.1 x.2) (r,t) := by
  have h := hr.trans hd
  have hL := h.trans hl
  have hw : Continuous (fun x : ℝ × ℝ => w d L x.1 x.2) := by unfold w; fun_prop
  have hf : Continuous (fun x : ℝ × ℝ => frac d L x.1 x.2 i) := by
    fin_cases i <;> simp [frac, w] <;> fun_prop
  have hw' := wpos hr hd hl t
  have h₁ : r/d ≠ 0 := by positivity
  have h₂ : r/L ≠ 0 := by positivity
  unfold term scale
  fun_prop (disch := first | exact Or.inl hw'.ne' | exact Or.inl h₁ | exact Or.inl h₂ | positivity)

theorem ang_cont (hr : 0 < r) (hd : r < d) (hl : d < L) :
    ContinuousAt (ang n i d L) r := by
  let : LocallyCompactSpace (Ioo 0 d) := isOpen_Ioo.locallyCompactSpace
  have hc : ContinuousOn (ang n i d L) (Ioo 0 d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_parametric_integral_of_continuous (f := fun r : Ioo 0 d =>
      fun t => term n i d L r t) _ isCompact_Icc
    rw [continuous_iff_continuousAt]
    intro x
    exact (term_cont n i x.1.2.1 x.1.2.2 hl x.2).comp
      (f := fun x : Ioo 0 d × ℝ => (x.1.val,x.2)) (by fun_prop)
  exact hc.continuousAt (Ioo_mem_nhds hr hd)

theorem power {m : ℕ} (hm : 0 < m) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (x*t^2)^((m:ℝ)/2-1) * t = x^((m:ℝ)/2-1) * t^(m-1) := by
  rw [Real.mul_rpow hx.le (sq_nonneg t), mul_assoc, ← Real.rpow_natCast_mul ht.le,
    ← Real.rpow_add_one ht.ne', show (↑(2:ℕ):ℝ)*((m:ℝ)/2-1)+1 = ↑(m-1:ℕ) by
      rw [Nat.cast_sub hm]; push_cast; ring, Real.rpow_natCast]

def plane (u v : ℝ) : E 3 := ![1-u-v,u,v]
def raw (n : Mult) (i : Fin 3) (u v : ℝ) :=
  if 0 < u ∧ 0 < v ∧ 0 < 1-u-v then
    normC n * (1-u-v)^(α n 0-1) * u^(α n 1-1) * v^(α n 2-1) * plane u v i
  else 0
def slice (n : Mult) (i : Fin 3) (d L r u : ℝ) := 1/L * raw n i u ((r-d*u)/L)

theorem jacobian (hn : ∀ j, 0 < n j) (hr : 0 < r) (hd : r < d) (hl : d < L)
    {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    |r/d*(2*sin t*cos t)| * slice n i d L r (r/d*sin t^2) = term n i d L r t := by
  have h := hr.trans hd
  have hL := h.trans hl
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos],ht.2⟩)
  have hv : (r-d*(r/d*sin t^2))/L = r/L*cos t^2 := by
    field_simp
    nlinarith [sin_sq_add_cos_sq t]
  have hw : 1-r/d*sin t^2-r/L*cos t^2 = w d L r t := by
    unfold w
    rw [sin_sq]
    field_simp
    ring
  have hp : plane (r/d*sin t^2) (r/L*cos t^2) = frac d L r t := by rw [plane, hw]; rfl
  rw [abs_of_pos (by positivity), slice, hv, raw, hp, hw,
    ite_eq_left ⟨by positivity, by positivity, wpos hr hd hl t⟩, term, scale,
    show (r/d)^α n 1 = (r/d)^(α n 1-1)*(r/d) by rw [← Real.rpow_add_one (div_pos hr h).ne', sub_add_cancel]]
  unfold α
  rw [(eq_div_iff hs.ne').mpr (power (hn 1) (div_pos hr h) hs),
      (eq_div_iff hc.ne').mpr (power (hn 2) (div_pos hr hL) hc)]
  field_simp

theorem apos (hn : ∀ j, 0 < n j) (j) : 0 < α n j := by
  unfold α
  exact div_pos (by exact_mod_cast hn j) two_pos

theorem raw_nn (hn : ∀ j, 0 < n j) (u v : ℝ) : 0 ≤ raw n i u v := by
  have h := apos n hn
  have hc : 0 < normC n := div_pos
    (Gamma_pos_of_pos (Finset.sum_pos (fun j _ => h j) Finset.univ_nonempty))
    (Finset.prod_pos fun j _ => Gamma_pos_of_pos (h j))
  unfold raw
  split
  · rename_i ht
    obtain ⟨hu,hv,hw⟩ := ht
    have hp : 0 < plane u v i := by fin_cases i <;> simp [plane] <;> linarith
    positivity
  · exact le_rfl

theorem raw_eq (p : E 2) :
    simplex.indicator (fun x => ENNReal.ofReal (Simplex.density (α n) x) *
      ENNReal.ofReal (Simplex.weights x i)) p = ENNReal.ofReal (raw n i (p 0) (p 1)) := by
  have he : p ∈ simplex ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < 1-p 0-p 1 := by
    simp [simplex, Fin.forall_fin_succ, Simplex.weights, Fin.sum_univ_two, sub_sub]
    tauto
  by_cases h : p ∈ simplex
  · rw [indicator_of_mem h, raw, ite_eq_left (he.mp h), mul_comm, ← ENNReal.ofReal_mul (h i).le]
    have hp : Simplex.weights p = plane (p 0) (p 1) := by
      funext j
      rw [Simplex.weights, Fin.sum_univ_two, ← sub_sub]
      fin_cases j <;> rfl
    rw [Simplex.density, hp, Fin.prod_univ_succ (f := fun j =>
      plane (p 0) (p 1) j ^ (α n j - 1))]
    simp [normC, Fin.prod_univ_succ, plane]
    congr 1
    ring
  · rw [indicator_of_notMem h, raw, ite_eq_right (mt he.mpr h), ENNReal.ofReal_zero]

private theorem mp : Measurable (fun p : ℝ × ℝ => raw n i p.1 p.2) := by
  unfold raw
  have hm : Measurable (fun p : ℝ × ℝ => plane p.1 p.2 i) := by
    fin_cases i <;> simp [plane] <;> fun_prop
  apply Measurable.ite
  · simp only [ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_const (by fun_prop)))
  all_goals fun_prop

theorem project (hn : ∀ j, 0 < n j) (d L : ℝ) (hL : 0 < L) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (p i) * f (d*p 1+L*p 2) ∂Normal.dirichlet (α n)) =
      ∫⁻ r, (∫⁻ u, ENNReal.ofReal (slice n i d L r u)) * f r := by
  have hm : Measurable (Simplex.weights (n := 2)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [Simplex.weights] <;> fun_prop
  have hs : MeasurableSet (simplex (n := 2)) := by
    simp only [simplex, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp hm)
  have hd : Measurable (fun p : E 2 => ENNReal.ofReal (Simplex.density (α n) p)) := by
    unfold Simplex.density
    fun_prop
  let F := fun p : ℝ × ℝ => ENNReal.ofReal (raw n i p.1 p.2) * f (d*p.1+L*p.2)
  have hF : Measurable F := (mp n i).ennreal_ofReal.mul (hf.comp (by fun_prop))
  rw [dirichlet_density _ (apos n hn), lintegral_map (by fun_prop) hm,
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop), ← lintegral_indicator hs]
  trans ∫⁻ p : ℝ × ℝ, F p
  · rw [← (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
      (MeasurableEquiv.finTwoArrow.measurableEmbedding) F]
    apply lintegral_congr
    intro p
    change _ = ENNReal.ofReal (raw n i (p 0) (p 1)) * f (d*p 0+L*p 1)
    rw [← raw_eq]
    by_cases h : p ∈ simplex
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Pi.mul_apply, mul_assoc]
      rfl
    · simp [h]
  rw [Measure.volume_eq_prod, lintegral_prod F hF.aemeasurable]
  let G := fun u r => ENNReal.ofReal (slice n i d L r u) * f r
  have hG : Measurable (Function.uncurry G) := by
    have h : Measurable (fun p : ℝ × ℝ => raw n i p.1 ((p.2-d*p.1)/L)) :=
      (mp n i).comp (show Measurable (fun p : ℝ × ℝ => (p.1,(p.2-d*p.1)/L)) by fun_prop)
    exact (measurable_const.mul h).ennreal_ofReal.mul (hf.comp measurable_snd)
  trans ∫⁻ u, ∫⁻ r, G u r
  · apply lintegral_congr
    intro u
    let v := fun r => (r-d*u)/L
    have he : v '' univ = univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => ⟨L*x+d*u, trivial, by simp [v, hL.ne']⟩⟩
    have hv : ∀ r ∈ univ, HasDerivWithinAt v (1/L) univ r :=
      fun r _ => (((hasDerivAt_id' r).sub_const (d*u)).div_const L).hasDerivWithinAt
    have hi : InjOn v univ := fun _ _ _ _ h =>
      sub_left_inj.mp (div_left_inj₀ hL.ne' |>.mp h)
    have hh := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hv hi
      (fun x => F (u,x))
    rw [he, setLIntegral_univ, setLIntegral_univ] at hh
    rw [hh]
    apply lintegral_congr
    intro r
    simp only [F, v, G, slice, abs_of_pos (one_div_pos.mpr hL),
      ENNReal.ofReal_mul (one_div_pos.mpr hL).le, mul_div_cancel₀ _ hL.ne', add_sub_cancel,
      mul_assoc]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  apply lintegral_congr
  intro r
  exact lintegral_mul_const _ (show Measurable (fun u => ENNReal.ofReal (slice n i d L r u)) from
    (measurable_const.mul ((mp n i).comp (show Measurable (fun u : ℝ => (u,(r-d*u)/L)) by fun_prop))).ennreal_ofReal)

theorem slice_eq (hn : ∀ j, 0 < n j) (hr : 0 < r) (hd : r < d) (hl : d < L) :
    (∫⁻ u, ENNReal.ofReal (slice n i d L r u)) = ENNReal.ofReal (ang n i d L r) := by
  have h := hr.trans hd
  have hL := h.trans hl
  have hR := hd.trans hl
  let f := fun t => r/d*sin t^2
  have mono : StrictMonoOn f (Icc 0 (π/2)) := by
    intro x hx y hy hxy
    have hsin := strictMonoOn_sin (show x ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [hx.1,pi_pos],hx.2⟩) ⟨by linarith [hy.1,pi_pos],hy.2⟩ hxy
    exact mul_lt_mul_of_pos_left (by nlinarith [sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])]) (by positivity : 0 < r/d)
  have him := (show Continuous f by unfold f; fun_prop).continuousOn.image_Ioo_of_strictMonoOn
    (by positivity : (0:ℝ) ≤ π/2) mono
  simp [f] at him
  have hf : ∀ t ∈ Ioo 0 (π/2), HasDerivWithinAt f (r/d*(2*sin t*cos t)) (Ioo 0 (π/2)) t := by
    intro t _
    simpa [f] using (((hasDerivAt_sin t).pow 2).const_mul (r/d)).hasDerivWithinAt
      (s := Ioo 0 (π/2))
  have hc : Continuous (term n i d L r) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (term_cont n i hr hd hl t).comp (f := fun u => (r,u)) (by fun_prop)
  have hi := hc.integrableOn_Icc (μ := volume) (a := 0) (b := π/2) |>.mono_set Ioo_subset_Icc_self
  have hn' : ∀ᵐ t ∂volume.restrict (Ioo 0 (π/2)), 0 ≤ term n i d L r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← jacobian n i hn hr hd hl ht, slice]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (raw_nn n i hn _ _))
  rw [ang, ← Measure.restrict_congr_set Ioo_ae_eq_Icc, ofReal_integral_eq_lintegral_ofReal hi hn']
  trans ∫⁻ u in Ioo 0 (r/d), ENNReal.ofReal (slice n i d L r u)
  · rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Ioo 0 (r/d)
    · rw [indicator_of_mem hu]
    have hn : ¬ (0 < u ∧ 0 < (r-d*u)/L ∧ 0 < 1-u-(r-d*u)/L) := by
      rintro ⟨a,b,_⟩
      exact hu ⟨a,(lt_div_iff₀ h).mpr (by nlinarith [(div_pos_iff_of_pos_right hL).mp b])⟩
    rw [indicator_of_notMem hu, slice, raw, ite_eq_right hn, mul_zero, ENNReal.ofReal_zero]
  · rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf
      (mono.injOn.mono Ioo_subset_Icc_self)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← ENNReal.ofReal_mul (abs_nonneg _), jacobian n i hn hr hd hl ht]

variable (S : Spectrum 3) (e : Equiv.Perm (Fin 3))

theorem permute :
    (dirichlet (shape S)).map (fun p => p ∘ e) = dirichlet (α (S.mult ∘ e)) := by
  have : ∀ j, IsProbabilityMeasure (gammaMeasure (shape S j) 1) :=
    fun j => isProbabilityMeasure_gammaMeasure (shape_pos S _) one_pos
  have h := measurePreserving_piCongrLeft (fun j => gammaMeasure (shape S j) 1) e
  change ((Measure.pi (fun j => gammaMeasure (shape S j) 1)).map proportions).map _ =
    (Measure.pi (fun j => gammaMeasure (shape S (e j)) 1)).map proportions
  rw [← h.map_eq, Measure.map_map measurable_proportions h.measurable,
    Measure.map_map (by unfold Function.comp; fun_prop) (measurable_proportions.comp h.measurable)]
  congr 1
  funext p j
  have he (a) : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e p (e a) = p a := by
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only [Function.comp_apply, proportions, he]
  rw [← Equiv.sum_comp e (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e p)]
  simp only [he]

/-- The permutation sends local coordinates to the original block indices. -/
theorem weighted (hd : 0 < d) (hl : d < L) (R : ℝ → ℝ) (hR : Measurable R)
    (he : ∀ p : E 3, ∑ j, p j = 1 → R (Z S p) = d*p (e 1)+L*p (e 2))
    {t : Set ℝ} (ht : MeasurableSet t) (hs : t ⊆ Ioo 0 d) :
    weightedDir S i (R ⁻¹' t) =
      ∫⁻ r in t, ENNReal.ofReal (ang (S.mult ∘ e) (e.symm i) d L r) := by
  let f := t.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator ht
  have hn : ∀ j, 0 < (S.mult ∘ e) j := fun _ => S.mult_pos _
  have hh := project _ (e.symm i) hn d L (hd.trans hl) f hf
  rw [← permute S e, lintegral_map (by fun_prop) (by unfold Function.comp; fun_prop)] at hh
  rw [weightedDir, Measure.map_apply (measurable_Z S) (hR ht),
    withDensity_apply _ ((measurable_Z S) (hR ht)), ← lintegral_indicator ((measurable_Z S) (hR ht)),
    ← lintegral_indicator ht]
  refine Eq.trans ?_ (hh.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [dirichlet_simplex S] with p hp
    by_cases h : R (Z S p) ∈ t
    · rw [indicator_of_mem (show p ∈ Z S ⁻¹' R ⁻¹' t from h)]
      rw [he p hp.2] at h
      simp [f, h]
    · rw [indicator_of_notMem (show p ∉ Z S ⁻¹' R ⁻¹' t from h)]
      rw [he p hp.2] at h
      simp [f, h]
  · apply lintegral_congr
    intro r
    by_cases hr : r ∈ t
    · rw [slice_eq _ _ hn (hs hr).1 (hs hr).2 hl]
      simp [f, hr]
    · simp [f, hr]

theorem ang_nn (hn : ∀ j, 0 < n j) (hr : 0 < r) (hd : r < d) (hl : d < L) :
    0 ≤ ang n i d L r := by
  have hL := (hr.trans hd).trans hl
  rw [ang, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← jacobian n i hn hr hd hl ht, slice]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (raw_nn n i hn _ _))

/-- Continuity upgrades equality of densities to pointwise equality inside a gap. -/
theorem point (hd : 0 < d) (hl : d < L) (R B : ℝ → ℝ)
    (hR : MeasurePreserving R volume volume) (hB : MeasurePreserving B volume volume)
    (hi : Function.LeftInverse B R) (hc : Continuous B)
    (he : ∀ p : E 3, ∑ j, p j = 1 → R (Z S p) = d*p (e 1)+L*p (e 2))
    (hb : ∀ u ∈ Ioo 0 d, ∀ j, S.lam j ≠ B u) :
    EqOn (ang (S.mult ∘ e) (e.symm i) d L) (fun u => deriv (cumulative S i) (B u)) (Ioo 0 d) := by
  let A := ang (S.mult ∘ e) (e.symm i) d L
  have ha : ContinuousOn A (Ioo 0 d) :=
    fun _ hu => (ang_cont _ _ hu.1 hu.2 hl).continuousWithinAt
  have hm : (fun u => ENNReal.ofReal (A u)) =ᵐ[volume.restrict (Ioo 0 d)]
      fun u => (weightedDir S i).rnDeriv volume (B u) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (ha.aemeasurable measurableSet_Ioo).ennreal_ofReal
      (((Measure.measurable_rnDeriv _ _).comp hB.measurable).aemeasurable) ?_
    intro t ht _
    rw [Measure.restrict_restrict ht, weighted i S e hd hl R hR.measurable he
      (ht.inter measurableSet_Ioo) inter_subset_right |>.symm,
      ← Measure.setLIntegral_rnDeriv (weightedDir_ac S i),
      ← hR.setLIntegral_comp_preimage (ht.inter measurableSet_Ioo)
        (show Measurable (fun u => (weightedDir S i).rnDeriv volume (B u)) from
          (Measure.measurable_rnDeriv _ _).comp hB.measurable)]
    simp only [hi _]
  apply Measure.eqOn_Ioo_of_ae_eq volume _ ha
  · intro u hu
    exact ((cumulative_twice S (EuclideanSpace.basisFun (Index S) ℝ)
      (fun j => sub_ne_zero.mpr (hb u hu j)) i).continuousAt.comp hc.continuousAt).continuousWithinAt
  · have hh := hB.quasiMeasurePreserving.ae (cumulative_ae S i)
    filter_upwards [hm, ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hh] with u hu h hh'
    have hn : 0 ≤ A u := ang_nn _ _ (fun _ => S.mult_pos _) h.1 h.2 hl
    change A u = deriv (cumulative S i) (B u)
    rw [hh', g, ← hu, ENNReal.toReal_ofReal hn]

open HGM.Fourier
def rev : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem lower (z : ℝ) (hz : z ∈ Ioo (S.lam 0) (S.lam 1)) :
    ang S.mult i (S.lam 1-S.lam 0) (S.lam 2-S.lam 0) (z-S.lam 0) =
      deriv (cumulative S i) z := by
  have hab := S.ordered (by decide : (0:Fin 3) < 1)
  have hbc := S.ordered (by decide : (1:Fin 3) < 2)
  have h := point i S (Equiv.refl _) (sub_pos.mpr hab) (sub_lt_sub_right hbc (S.lam 0))
    _ _ (measurePreserving_sub_right volume (S.lam 0)) (measurePreserving_add_right volume (S.lam 0))
    (fun _ => sub_add_cancel _ _) (by fun_prop)
    (by
      intro p h
      simp [Z, Fin.sum_univ_succ, ← add_assoc]
      exact (Examples.Three.coords _ _ _ p h).1)
    (by
      intro u hu j
      fin_cases j <;> simp <;> linarith [hu.1,hu.2]) (show z-S.lam 0 ∈ Ioo 0 (S.lam 1-S.lam 0)
      from ⟨sub_pos.mpr hz.1, sub_lt_sub_right hz.2 _⟩)
  simpa using h

theorem upper (z : ℝ) (hz : z ∈ Ioo (S.lam 1) (S.lam 2)) :
    ang (S.mult ∘ rev) (rev i) (S.lam 2-S.lam 1) (S.lam 2-S.lam 0) (S.lam 2-z) =
      deriv (cumulative S i) z := by
  have hab := S.ordered (by decide : (0:Fin 3) < 1)
  have hbc := S.ordered (by decide : (1:Fin 3) < 2)
  have h := point i S rev (sub_pos.mpr hbc) (sub_lt_sub_left hab (S.lam 2))
    _ _ (volume.measurePreserving_sub_left (S.lam 2)) (volume.measurePreserving_sub_left (S.lam 2))
    (fun _ => sub_sub_cancel _ _) (by fun_prop)
    (by
      intro p h
      simp [Z, Fin.sum_univ_succ, ← add_assoc, show rev 1 = 1 by decide, show rev 2 = 0 by decide]
      exact (Examples.Three.coords _ _ _ p h).2)
    (by
      intro u hu j
      fin_cases j <;> simp <;> linarith [hu.1,hu.2]) (show S.lam 2-z ∈ Ioo 0 (S.lam 2-S.lam 1)
      from ⟨sub_pos.mpr hz.2, sub_lt_sub_left hz.1 _⟩)
  simpa [rev] using h

open HGM.Normal.Direction
theorem outside (z : ℝ) (hz : z ∉ band S) : deriv (cumulative S i) z = 0 := by
  have hc : cumulative S i =ᶠ[𝓝 z] fun _ => cumulative S i z := by
    have hh : ∀ᶠ x in 𝓝 z, ∀ t ∈ band S, t ≤ x ↔ t ≤ z := by
      by_cases h : z < lo S
      · filter_upwards [gt_mem_nhds h] with x hx t ht
        exact iff_of_false (not_le.mpr (hx.trans_le ht.1)) (not_le.mpr (h.trans_le ht.1))
      · have h' : hi S < z := lt_of_not_ge fun le => hz ⟨le_of_not_gt h, le⟩
        filter_upwards [lt_mem_nhds h'] with x hx t ht
        exact iff_of_true (ht.2.trans hx.le) (ht.2.trans h'.le)
    filter_upwards [hh] with x hx
    rw [cumulative, cumulative, g_density S i measurableSet_Iic, g_density S i measurableSet_Iic]
    apply setIntegral_congr_set
    filter_upwards [Z_mem S] with w hw
    exact hx _ hw
  exact hc.deriv_eq.trans (deriv_const _ _)

/-- Zero is a convention at the three knots. -/
def angular (S : Spectrum 3) (i : Fin 3) (z : ℝ) :=
  if z ∈ Ioo (S.lam 0) (S.lam 1) then
    ang S.mult i (S.lam 1-S.lam 0) (S.lam 2-S.lam 0) (z-S.lam 0)
  else if z ∈ Ioo (S.lam 1) (S.lam 2) then
    ang (S.mult ∘ rev) (rev i) (S.lam 2-S.lam 1) (S.lam 2-S.lam 0) (S.lam 2-z)
  else 0

theorem off_knots (z : ℝ) (hz : ∀ j, z ≠ S.lam j) :
    angular S i z = deriv (cumulative S i) z := by
  unfold angular
  split
  · exact lower i S z ‹_›
  split
  · exact upper i S z ‹_›
  · symm
    apply outside
    change z ∉ Icc (S.lam 0) (S.lam 2)
    simp only [mem_Icc, mem_Ioo] at *
    grind

theorem agrees : UsesEq5 S (angular S) := by
  intro j z hz
  rw [off_knots j S z hz]
  exact equation5 S z j hz

theorem angular_ae : angular S i =ᵐ[volume] g S i := density_ae S (agrees S) i

theorem initial (b : OrthonormalBasis (Index S) ℝ (Space S)) {gap : Gap 3} {x y : ℝ}
    (p : (x,y) ∈ region S gap) :
    assemble S (angular S) x y = (moments S b).state x y :=
  assemble_eq S b (agrees S) p

end HGM.Reference.Angular
