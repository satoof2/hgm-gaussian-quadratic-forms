module
public import HGM.Examples.ThreeDensity
public import HGM.Fourier.Spline

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set HGM.Normal HGM.Normal.Simplex
open scoped ENNReal
namespace HGM.Reference.Seven
open Examples.Three
set_option maxHeartbeats 1200000

def seven : Spectrum 4 where
  two_le := by decide
  lam := ![1,3,4,7]
  ordered := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  pos := by intro i; fin_cases i <;> norm_num
  mult := ![1,2,1,3]
  mult_pos := by intro i; fin_cases i <;> norm_num

def rest : Spectrum 3 where
  two_le := by decide
  lam := ![1,4,7]
  ordered := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  pos := by intro i; fin_cases i <;> norm_num
  mult := ![1,1,3]
  mult_pos := by intro i; fin_cases i <;> norm_num

def pair : E 2 := ![1,5/2]
def raw (s : Spectrum n) := Measure.pi (fun i => chi (s.mult i))
def total (z : E 3) := ∑ i, z i
def rem3 (z : E 4) : E 3 := fun j => z ((1 : Fin 4).succAbove j)
def ratio (z : E 4) := total (rem3 z)/(z 1+total (rem3 z))
def residual (z : E 4) := proportions (rem3 z)
def mix (z : E 4) := (ratio z,residual z)
def law := (dirichlet pair).map (fun p => p 1)

theorem radial :
    MeasurePreserving (fun z => (total z, proportions z)) (raw rest)
      ((chi 5).prod (dirichlet (shape rest))) := by
  refine ⟨by unfold total proportions; fun_prop, ?_⟩
  let b := EuclideanSpace.basisFun (Index rest) ℝ
  have e : rest.n = 5 := by norm_num [Spectrum.n,rest,Fin.sum_univ_succ]
  unfold raw
  rw [← joint_law rest b, Measure.map_map (by unfold total proportions; fun_prop)
    (measurable_pi_iff.mpr (measurable_R rest b)), ← e]
  exact X_W_law rest b

theorem pair_law : MeasurePreserving (fun p : ℝ × ℝ => p.2/(p.1+p.2))
    ((chi 2).prod (chi 5)) law := by
  let μ := fun i : Fin 2 => gammaMeasure (pair i) (1/2)
  have hp (i : Fin 2) : 0 < pair i := by fin_cases i <;> norm_num [pair]
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    isProbabilityMeasure_gammaMeasure (hp i) (by norm_num)
  have H := measurePreserving_piFinTwo μ
  refine ⟨by fun_prop, ?_⟩
  have e : (μ 0).prod (μ 1) = (chi 2).prod (chi 5) := by norm_num [μ,pair,chi]
  rw [← e, ← H.map_eq, Measure.map_map (by fun_prop) H.measurable, law,
    ← proportions_law pair hp (by norm_num : (0:ℝ) < 1/2),
    Measure.map_map (measurable_pi_apply _) measurable_proportions]
  apply congrArg (fun f => Measure.map f (Measure.pi μ))
  funext z
  change z 1/(z 0+z 1) = z 1/(∑ i, z i)
  rw [Fin.sum_univ_two]

theorem joint : MeasurePreserving mix (raw seven) (law.prod (dirichlet (shape rest))) := by
  let μ := fun i => chi (seven.mult i)
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => chi_prob (seven.mult_pos i)
  let : IsProbabilityMeasure (chi 2) := chi_prob (by decide)
  let : IsProbabilityMeasure (chi 5) := chi_prob (by decide)
  let : IsProbabilityMeasure (dirichlet (shape rest)) := dirichlet_prob _ (shape_pos rest)
  let : IsProbabilityMeasure (raw rest) := by
    let : ∀ i, IsProbabilityMeasure (chi (rest.mult i)) := fun i => chi_prob (rest.mult_pos i)
    unfold raw; infer_instance
  have A : MeasurePreserving (fun z : E 4 => (z 1,rem3 z)) (raw seven)
      ((chi 2).prod (raw rest)) := by
    have e : (fun i : Fin 3 => μ ((1:Fin 4).succAbove i)) = fun i => chi (rest.mult i) := by
      funext i; fin_cases i <;> rfl
    have H := measurePreserving_piFinSuccAbove μ 1
    rw [e] at H
    exact H
  have B := ((MeasurePreserving.id (chi 2)).prod radial).comp A
  have C := ((measurePreserving_prodAssoc (chi 2) (chi 5)
    (dirichlet (shape rest))).symm MeasurableEquiv.prodAssoc).comp B
  exact (pair_law.prod (MeasurePreserving.id _)).comp C


theorem beta {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂law) =
    ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (5/2*t^((3:ℝ)/2))*f t := by
  have hm : Measurable (Simplex.weights (n := 1)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [Simplex.weights] <;> fun_prop
  have hd : Measurable (fun u => ENNReal.ofReal (Simplex.density pair u)) := by
    unfold Simplex.density; fun_prop
  have ms : MeasurableSet (simplex (n := 1)) := by
    simp only [simplex, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).comp hm)
  rw [law, lintegral_map hf (measurable_pi_apply _), dirichlet_density pair
    (by intro i; fin_cases i <;> norm_num [pair]), lintegral_map (by fun_prop) hm,
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop), ← lintegral_indicator ms,
    ← lintegral_indicator measurableSet_Ioo, ← (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
  apply lintegral_congr
  intro u
  change _ = (Ioo (0:ℝ) 1).indicator _ (u 0)
  have m : u ∈ simplex ↔ u 0 ∈ Ioo (0:ℝ) 1 := by
    simp [simplex,Simplex.weights,Fin.forall_fin_succ]; tauto
  by_cases h : u ∈ simplex
  · rw [indicator_of_mem h, indicator_of_mem (m.mp h)]
    have e : Simplex.density pair u = 5/2*u 0^((3:ℝ)/2) := by
      rw [Fourier.Spline.beta_check]
      simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.rpow_zero,
        one_mul, Gamma_one, show (5:ℝ)/2-1 = 3/2 by norm_num,
        show (1:ℝ)+5/2 = 5/2+1 by ring, Gamma_add_one (by norm_num : (5:ℝ)/2 ≠ 0)]
      rw [mul_div_cancel_right₀ _ (Gamma_pos_of_pos (by norm_num : (0:ℝ)<5/2)).ne']
    simp only [Pi.mul_apply,e]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (mt m.mpr h)]

theorem square {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂law) = ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (5*v^4)*f (v^2) := by
  have M : StrictMonoOn (fun v : ℝ => v^2) (Icc 0 1) := by
    intro a ha b hb h; nlinarith [ha.1]
  have im := (show Continuous (fun v : ℝ => v^2) by fun_prop).continuousOn.image_Ioo_of_strictMonoOn
    (by norm_num : (0:ℝ) ≤ 1) M
  norm_num at im
  have d : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun v => v^2) (2*t) (Ioo 0 1) t := by
    intro t _; simpa using! ((hasDerivAt_id' t).pow 2).hasDerivWithinAt (s := Ioo 0 1)
  rw [beta hf, ← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo d
    (M.injOn.mono Ioo_subset_Icc_self), im]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have h := hv.1
  have he : (v^2)^((3:ℝ)/2) = v^3 := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Real.rpow_add_one (by positivity : v^2 ≠ 0),
      ← sqrt_eq_rpow, sqrt_sq hv.1.le]; ring
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), he, abs_of_pos (mul_pos two_pos hv.1)]
  ring_nf


abbrev Basis := OrthonormalBasis (Index seven) ℝ (Space seven)
def groups (b : Basis) (x : Space seven) := fun i => R seven b i x

theorem gaussian (b : Basis) :
    MeasurePreserving (mix ∘ groups b) (standard (Index seven))
      (law.prod (dirichlet (shape rest))) :=
  joint.comp ⟨measurable_pi_iff.mpr (measurable_R seven b),joint_law seven b⟩

theorem reconstruct (z : E 4) (hz : 0 < total (rem3 z)) (ha : 0 < ∑ i, z i) :
    Z seven (proportions z) = 3+ratio z*(Z rest (residual z)-3) := by
  have e : rem3 z = ![z 0,z 2,z 3] := by funext i; fin_cases i <;> rfl
  simp [ratio,residual,Z,seven,rest,proportions,total,e,Fin.sum_univ_succ] at hz ha ⊢
  have he : z 1+(z 0+(z 2+z 3)) = z 0+(z 1+(z 2+z 3)) := by ring
  rw [he]
  field_simp
  ring

theorem weighted :
    dirichlet (shape rest) = ENNReal.ofReal 3 •
      (dirichlet half).withDensity (fun w => ENNReal.ofReal (w 2)) := by
  have h : Fourier.Spline.raise half 2 = shape rest := by
    funext i; fin_cases i <;> norm_num [shape,rest,Fourier.Spline.raise,half]
  rw [Fourier.Spline.weighted_law half (by intro i; norm_num [half]), h, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num [half]

private theorem mp : Measurable (fun p : ℝ × ℝ => plane p.1 p.2) := by
  unfold plane
  apply Measurable.ite
  · simp only [ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_const (by fun_prop)))
  all_goals fun_prop

def wt (b : Bool) (u v : ℝ) := if b then 1-u-v else v
@[fun_prop] theorem mw (b : Bool) : Measurable (Function.uncurry (wt b)) := by
  change Measurable (fun p : ℝ × ℝ => wt b p.1 p.2)
  cases b <;> simp [wt] <;> fun_prop

def ws (b : Bool) (d L r u : ℝ) := ENNReal.ofReal (slice d L r u) *
  ENNReal.ofReal (wt b u ((r-d*u)/L))

-- Weighted version of Examples.Three.project, retaining the fibre coordinate.
theorem projectW (b : Bool) (d L : ℝ) (hL : 0 < L) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (wt b (p 1) (p 2)) * f (d*p 1+L*p 2) ∂Normal.dirichlet half) =
      ∫⁻ r, (∫⁻ u, ws b d L r u) * f r := by
  have hm : Measurable (Simplex.weights (n := 2)) := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp [Simplex.weights] <;> fun_prop
  have hs : MeasurableSet (simplex (n := 2)) := by
    simp only [simplex, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp hm)
  have hd : Measurable (fun p : E 2 => ENNReal.ofReal (Simplex.density half p)) := by
    unfold Simplex.density
    fun_prop
  let F := fun p : ℝ × ℝ => ENNReal.ofReal (plane p.1 p.2) * (ENNReal.ofReal (wt b p.1 p.2) * f (d*p.1+L*p.2))
  have hF : Measurable F := mp.ennreal_ofReal.mul ((mw b).ennreal_ofReal.mul (hf.comp (by fun_prop)))
  have mw' : Measurable (fun p : E 3 => wt b (p 1) (p 2)) := (mw b).comp (show Measurable (fun p : E 3 => (p 1,p 2)) by fun_prop)
  have hq : Measurable (fun p : E 3 => ENNReal.ofReal (wt b (p 1) (p 2))*f (d*p 1+L*p 2)) := mw'.ennreal_ofReal.mul (hf.comp (by fun_prop))
  rw [dirichlet_density _ (fun _ => by norm_num [half]), lintegral_map hq hm,
    lintegral_withDensity_eq_lintegral_mul _ hd (by exact hq.comp hm), ← lintegral_indicator hs]
  trans ∫⁻ p : ℝ × ℝ, F p
  · rw [← (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
      (MeasurableEquiv.finTwoArrow.measurableEmbedding) F]
    apply lintegral_congr
    intro p
    change _ = ENNReal.ofReal (plane (p 0) (p 1)) * (ENNReal.ofReal (wt b (p 0) (p 1)) * f (d*p 0+L*p 1))
    rw [← plane_eq]
    by_cases h : p ∈ simplex
    · rw [indicator_of_mem h, indicator_of_mem h]; rfl
    · simp [h]
  rw [Measure.volume_eq_prod, lintegral_prod F hF.aemeasurable]
  let G := fun u r => ws b d L r u * f r
  have hG : Measurable (Function.uncurry G) := by
    have h : Measurable (fun p : ℝ × ℝ => plane p.1 ((p.2-d*p.1)/L)) :=
      mp.comp (show Measurable (fun p : ℝ × ℝ => (p.1,(p.2-d*p.1)/L)) by fun_prop)
    have w := (mw b).comp (show Measurable (fun p : ℝ × ℝ => (p.1,(p.2-d*p.1)/L)) by fun_prop)
    exact ((measurable_const.mul h).ennreal_ofReal.mul w.ennreal_ofReal).mul (hf.comp measurable_snd)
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
    simp only [F, v, G, ws, slice, abs_of_pos (one_div_pos.mpr hL),
      ENNReal.ofReal_mul (one_div_pos.mpr hL).le, mul_div_cancel₀ _ hL.ne', add_sub_cancel,
      mul_assoc]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  apply lintegral_congr
  intro r
  exact lintegral_mul_const _ ((show Measurable (fun u => ENNReal.ofReal (slice d L r u)) from
    (measurable_const.mul (mp.comp (show Measurable (fun u : ℝ => (u,(r-d*u)/L)) by fun_prop))).ennreal_ofReal).mul
    ((mw b).comp (show Measurable (fun u : ℝ => (u,(r-d*u)/L)) by fun_prop)).ennreal_ofReal)


def ellipticE (m : ℝ) := ∫ t in Ioo 0 (π/2), √(1-m*sin t^2)
def J (m : ℝ) := if m = 0 then π/4 else (K m-ellipticE m)/m
def A (b : Bool) (r : ℝ) := if b then 1-r/6 else r/6
def code (b : Bool) (r : ℝ) :=
  (A b r*K (r/(6-r)) - r/6*J (r/(6-r))) / (π*√(3*(6-r)))

theorem moments {m : ℝ} (hm : m ∈ Ioo 0 1) :
    J m = ∫ t in Ioo 0 (π/2), sin t^2 * kernel m t := by
  have hk : Continuous (kernel m) :=
    continuous_const.div (by fun_prop) (fun t => (sqrt_pos.mpr (rad_pos hm t)).ne')
  have he : Continuous (fun t => √(1-m*sin t^2)) := by fun_prop
  rw [J, ite_eq_right hm.1.ne', K, ellipticE, ← integral_sub
    (hk.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (he.integrableOn_Icc.mono_set Ioo_subset_Icc_self), ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  have hp := rad_pos hm t
  dsimp only [kernel]
  field_simp [hm.1.ne']
  nlinarith [sq_sqrt hp.le]

theorem fibre (b : Bool) {r : ℝ} (hr : 0 < r) (hd : r < 3) :
    (∫⁻ u, ws b 3 6 r u) = ENNReal.ofReal (code b r) := by
  have hl : (3:ℝ) < 6 := by norm_num
  have e : param 3 6 r = r/(6-r) := by unfold param; field_simp [show 6-r ≠ 0 by linarith]; ring
  have hm := param_mem hr hd hl
  rw [e] at hm
  let m := r/(6-r)
  let f := fun t => r/3*sin t^2
  have mono : StrictMonoOn f (Icc 0 (π/2)) := by
    intro x hx y hy hxy
    have hs := strictMonoOn_sin (show x ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [hx.1,pi_pos],hx.2⟩) ⟨by linarith [hy.1,pi_pos],hy.2⟩ hxy
    exact mul_lt_mul_of_pos_left (by nlinarith [sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])]) (by positivity : 0 < r/3)
  have him := (show Continuous f by unfold f; fun_prop).continuousOn.image_Ioo_of_strictMonoOn
    (by positivity : (0:ℝ) ≤ π/2) mono
  simp [f] at him
  have hf : ∀ t ∈ Ioo 0 (π/2), HasDerivWithinAt f (r/3*(2*sin t*cos t)) (Ioo 0 (π/2)) t := by
    intro t _
    simpa [f] using (((hasDerivAt_sin t).pow 2).const_mul (r/3)).hasDerivWithinAt
      (s := Ioo 0 (π/2))
  have hk : Continuous (kernel m) :=
    continuous_const.div (by fun_prop) (fun t => (sqrt_pos.mpr (rad_pos hm t)).ne')
  have hc : Continuous (fun t => sin t^2*kernel m t) := by fun_prop
  have i := (hk.const_mul (A b r)).integrableOn_Icc (μ := volume) (a := 0) (b := π/2)
    |>.mono_set Ioo_subset_Icc_self
  have j := (hc.const_mul (r/6)).integrableOn_Icc (μ := volume) (a := 0) (b := π/2)
    |>.mono_set Ioo_subset_Icc_self
  have pos (t : ℝ) : 0 ≤ A b r-r/6*sin t^2 := by
    cases b <;> simp only [A, Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [mul_nonneg hr.le (sq_nonneg (cos t)),congrArg (r * ·) (sin_sq_add_cos_sq t)]
  rw [code,moments hm,K,← integral_const_mul,← integral_const_mul,← integral_sub i j,
    ← integral_div, ofReal_integral_eq_lintegral_ofReal (by exact (i.sub j).div_const _) (ae_of_all _ (fun t => by
      rw [← mul_assoc, ← sub_mul]
      exact div_nonneg (mul_nonneg (pos t) (by unfold kernel; positivity)) (by positivity)))]
  trans ∫⁻ u in Ioo 0 (r/3), ws b 3 6 r u
  · rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Ioo 0 (r/3)
    · rw [indicator_of_mem hu]
    have hn : ¬ (0 < u ∧ 0 < (r-3*u)/6 ∧ 0 < 1-u-(r-3*u)/6) := by
      rintro ⟨a,c,_⟩
      exact hu ⟨a,by linarith⟩
    rw [indicator_of_notMem hu,ws,slice,plane,ite_eq_right hn,mul_zero,ENNReal.ofReal_zero,zero_mul]
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf
      (mono.injOn.mono Ioo_subset_Icc_self)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have w : wt b (f t) ((r-3*f t)/6) = A b r-r/6*sin t^2 := by
    cases b <;> simp [wt,A,f] <;> ring
  rw [ws, w, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  unfold f
  rw [angle hr hd hl ht,e,← ENNReal.ofReal_mul (by unfold kernel; positivity)]
  congr 1
  ring



def branch (b : Bool) (r : ℝ) := if b then 7-r else 1+r
def dist (b : Bool) (s : ℝ) := if b then 7-s else s-1

theorem complement (b : Bool) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 3) :
    min (branch b r-1) (7-branch b r) = r ∧
    2*|branch b r-4|/(6-r) = 1-r/(6-r) ∧
    (branch b r < 4 ↔ b = false) := by
  have a := hr.2
  cases b <;> simp [branch, min_def] <;> refine ⟨by intro; linarith, ?_, by linarith⟩
  · rw [abs_of_neg (by linarith : 1+r-4 < 0)]; field_simp [show 6-r ≠ 0 by linarith]; ring
  · rw [abs_of_pos (by linarith : 0 < 7-r-4)]; field_simp [show 6-r ≠ 0 by linarith]; ring

theorem side (b : Bool) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, (Ioo (0:ℝ) 3).indicator (fun r => f (branch b r))
      (dist b (Z rest w)) ∂dirichlet (shape rest)) =
    ∫⁻ r in Ioo (0:ℝ) 3, ENNReal.ofReal (3*code b r)*f (branch b r) := by
  let g := (Ioo (0:ℝ) 3).indicator (fun r => f (branch b r))
  have hg : Measurable g := (hf.comp (show Measurable (branch b) by
    cases b <;> unfold branch <;> simp <;> fun_prop)).indicator measurableSet_Ioo
  have md : Measurable (dist b) := by cases b <;> unfold dist <;> simp <;> fun_prop
  have hq : Measurable (fun w => g (dist b (Z rest w))) :=
    hg.comp (md.comp (measurable_Z rest))
  rw [weighted,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _
    (measurable_pi_apply (2:Fin 3)).ennreal_ofReal hq]
  have he : (∫⁻ w, ENNReal.ofReal (w 2)*g (dist b (Z rest w)) ∂dirichlet half) =
      ∫⁻ w, ENNReal.ofReal (wt b (w 1) (w 2))*g (3*w 1+6*w 2) ∂dirichlet half := by
    let s := {rest with mult := fun _ => 1, mult_pos := fun _ => by decide}
    have hs : shape s = half := by funext i; norm_num [shape,s,half]
    have H := dirichlet_simplex s
    rw [hs] at H
    cases b
    · apply lintegral_congr_ae
      filter_upwards [H] with w hw
      have e : dist false (Z rest w) = 3*w 1+6*w 2 := by
        have a := hw.2
        simp [dist,Z,rest,Fin.sum_univ_succ] at a ⊢; linarith
      rw [e]; rfl
    · conv_lhs => rw [← swap, lintegral_map (by
        have h : Measurable (fun w : E 3 => g (dist true (Z rest w))) := hq
        exact (measurable_pi_apply _).ennreal_ofReal.mul h) (by fun_prop)]
      apply lintegral_congr_ae
      filter_upwards [H] with w hw
      have a := hw.2
      simp [Fin.sum_univ_succ] at a
      simp only [dist, Z, rest,Fin.sum_univ_succ, wt, ↓reduceIte]
      norm_num [show Equiv.swap (0:Fin 3) 2 1 = 1 by decide]
      congr 2 <;> linarith
  change ENNReal.ofReal 3 * (∫⁻ w, ENNReal.ofReal (w 2)*g (dist b (Z rest w)) ∂dirichlet half) = _
  rw [he,projectW b 3 6 (by norm_num) g hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Ioo (0:ℝ) 3
  · unfold g
    rw [indicator_of_mem hr,indicator_of_mem hr,fibre b hr.1 hr.2,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),mul_assoc]
  · simp [g,hr]


def outer (b : Bool) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ r in Ioo (0:ℝ) 3, ENNReal.ofReal (3*code b r)*f (branch b r)

theorem direction {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (Z rest w) ∂dirichlet (shape rest)) = outer false f + outer true f := by
  let H := fun b w => (Ioo (0:ℝ) 3).indicator (fun r => f (branch b r)) (dist b (Z rest w))
  have hm : Measurable (H false) := by
    exact ((hf.comp (show Measurable (branch false) by unfold branch; simp; fun_prop)).indicator
      measurableSet_Ioo).comp ((show Measurable (dist false) by unfold dist; simp; fun_prop).comp (measurable_Z rest))
  have na (t : ℝ) : ∀ᵐ w ∂dirichlet (shape rest), Z rest w ≠ t := by
    exact ae_of_ae_map (measurable_Z rest).aemeasurable
      ((Z_ac rest).ae_le (show ∀ᵐ z : ℝ, z ≠ t by simp [ae_iff]))
  unfold outer
  rw [← side false hf,← side true hf,← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [Direction.Z_mem rest,na 1,na 4,na 7] with w hw h1 h4 h7
  change Z rest w ∈ Icc (1:ℝ) 7 at hw
  have lo := lt_of_le_of_ne hw.1 (Ne.symm h1)
  have hi := lt_of_le_of_ne hw.2 h7
  change _ = H false w + H true w
  rcases lt_or_gt_of_ne h4 with l|l
  · have a : Z rest w-1 ∈ Ioo (0:ℝ) 3 := ⟨by linarith,by linarith⟩
    have b : 7-Z rest w ∉ Ioo (0:ℝ) 3 := fun h => by linarith [h.2]
    simp [H,dist,a,b,branch]
  · have a : Z rest w-1 ∉ Ioo (0:ℝ) 3 := fun h => by linarith [h.2]
    have b : 7-Z rest w ∈ Ioo (0:ℝ) 3 := ⟨by linarith,by linarith⟩
    simp [H,dist,a,b,branch]



def prob (x y s : ℝ) := chi 7 (Iic (min x (y/s)))
def inner (x y s : ℝ) :=
  ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (5*v^4) * prob x y (3+v^2*(s-3))

theorem measurable_prob (x y : ℝ) : Measurable (prob x y) := by
  have h : Monotone (fun a : ℝ => chi 7 (Iic a)) :=
    fun _ _ e => measure_mono (Iic_subset_Iic.mpr e)
  exact h.measurable.comp (show Measurable (fun s => min x (y/s)) by fun_prop)

theorem measurable_inner (x y : ℝ) : Measurable (inner x y) := by
  have h : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (5*p.2^4) * prob x y (3+p.2^2*(p.1-3))) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (5*p.2^4))).mul
      ((measurable_prob x y).comp (by fun_prop))
  exact h.lintegral_prod_right

theorem integral7 (b : Basis) (x y : ℝ) :
    F seven b x y =
    (∫⁻ w, prob x y (Z seven (W seven b w)) ∂standard (Index seven)).toReal := by
  let := chi_prob (n_pos seven)
  let := dirichlet_prob _ (shape_pos seven)
  let S := {p : ℝ × E 4 | p.1 ≤ min x (y/Z seven p.2)}
  have hS : MeasurableSet S := measurableSet_le measurable_fst
    (measurable_const.min (measurable_const.div ((measurable_Z seven).comp measurable_snd)))
  have e : (standard (Index seven)) (event seven b x y) =
      ((chi seven.n).prod (dirichlet (shape seven))) S := by
    rw [← X_W_law seven b, Measure.map_apply
      ((measurable_X seven b).prodMk (measurable_W seven b)) hS]
    apply measure_congr
    filter_upwards [X_pos seven b,ae_of_ae_map (measurable_W seven b).aemeasurable
      (show ∀ᵐ p ∂(standard (Index seven)).map (W seven b), Z seven p ∈ Direction.band seven by
        rw [W_law]; exact Direction.Z_mem seven)] with w hw hz
    have h := (Direction.lo_pos seven).trans_le hz.1
    have h' : X seven b w*Z seven (W seven b w) = Y seven b w := by
      rw [Z_W,mul_div_cancel₀ _ hw.ne']
    simp [event,S,le_min_iff,le_div_iff₀ h,h']
  have n : seven.n = 7 := by norm_num [Spectrum.n,seven,Fin.sum_univ_succ]
  have H : Measurable (fun p => prob x y (Z seven p)) :=
    (measurable_prob x y).comp (measurable_Z seven)
  rw [F,Measure.real,e,Measure.prod_apply_symm hS,n,← W_law seven b]
  exact congrArg ENNReal.toReal (lintegral_map H (measurable_W seven b))

theorem reference7 (b : Basis) (x y : ℝ) :
    F seven b x y = (outer false (inner x y) + outer true (inner x y)).toReal := by
  let := dirichlet_prob _ (shape_pos rest)
  let : IsProbabilityMeasure law := by
    let := dirichlet_prob pair (by intro i; fin_cases i <;> norm_num [pair])
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (1 : Fin 2)).aemeasurable).mpr inferInstance
  let f := fun p : ℝ × E 3 => prob x y (3+p.1*(Z rest p.2-3))
  have hf : Measurable f := (measurable_prob x y).comp (by
    have := measurable_Z rest; fun_prop)
  rw [integral7,← direction (measurable_inner x y)]
  apply congrArg ENNReal.toReal
  trans ∫⁻ p, f p ∂law.prod (dirichlet (shape rest))
  · rw [← (gaussian b).map_eq,lintegral_map hf (gaussian b).measurable]
    apply lintegral_congr_ae
    filter_upwards [X_pos seven b,ae_all_iff.mpr (R_pos seven b)] with w hw hr
    have hz : 0 < total (rem3 (groups b w)) :=
      Finset.sum_pos (fun i _ => hr _) Finset.univ_nonempty
    exact congrArg (prob x y) (reconstruct (groups b w) hz hw)
  rw [lintegral_prod_symm f hf.aemeasurable]
  apply lintegral_congr
  intro w
  exact square (f := fun t => f (t,w)) (hf.comp (by fun_prop))

def cut (x y s : ℝ) := if s = 3 then -1 else (y/x-3)/(s-3)
theorem switch {s x y v : ℝ} (hs : s ≠ 3) (hx : 0 < x) :
    (x*(3+v^2*(s-3)) = y ↔ v^2 = cut x y s) := by
  rw [cut,ite_eq_right hs,eq_div_iff (sub_ne_zero.mpr hs),eq_sub_iff_add_eq,
    eq_div_iff hx.ne']
  ring_nf

theorem interior_cut {s x y : ℝ} (hs : s ≠ 3) (hx : 0 < x) :
    cut x y s ∈ Ioo (0:ℝ) 1 ↔ ∃ v ∈ Ioo (0:ℝ) 1, x*(3+v^2*(s-3)) = y := by
  constructor
  · intro h
    have t := sqrt_pos.mpr h.1
    have e := sq_sqrt h.1.le
    exact ⟨_,⟨t,by nlinarith [h.2]⟩,(switch hs hx).mpr e⟩
  · rintro ⟨v,hv,e⟩
    rw [← (switch hs hx).mp e]
    exact ⟨pow_pos hv.1 _,by nlinarith [hv.1,hv.2]⟩

theorem no_cut (x y v : ℝ) :
    cut x y 3 = -1 ∧ 3+v^2*((3:ℝ)-3) = 3 := by simp [cut]


theorem choose_x {s x y v : ℝ} (hs : s ≠ 3) (hx : 0 < x)
    (h : 0 < 3+v^2*(s-3)) :
    x ≤ y/(3+v^2*(s-3)) ↔ (v^2-cut x y s)*(s-3) ≤ 0 := by
  rw [le_div_iff₀ h,cut,ite_eq_right hs,sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hs)]
  rw [show v^2*(s-3)-(y/x-3) = (3+v^2*(s-3))-y/x by ring,
    sub_nonpos,le_div_iff₀ hx,mul_comm]

theorem branch_pos {s v : ℝ} (hs : 1 ≤ s) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < 3+v^2*(s-3) := by
  nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hs),hv.1,hv.2]

end HGM.Reference.Seven
