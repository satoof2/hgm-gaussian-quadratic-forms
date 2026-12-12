module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HGM.IntegrationByParts

public import HGM.T5.Distributions
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace HGM.T5.BoundaryExample
abbrev P := ℝ × ℝ

def Q := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
def W := {z : P | z.1 < z.2 ∧ z.2 < 3*z.1}
def L : P →L[ℝ] P := LinearMap.toContinuousLinearMap
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1,1;1,3])
def U (z : P) := (3*z.1-z.2)/2
def V (z : P) := (z.2-z.1)/2
def f (z : P) := Real.exp (-(z.1/2))/8
def M₁ (z : P) := U z * f z
def M₂ (z : P) := V z * f z

theorem L_apply (r : P) : L r = (r.1+r.2, r.1+3*r.2) := by
  simp [L, Matrix.toLin_finTwoProd_toContinuousLinearMap]

theorem jacobian : L.det = 2 := by
  norm_num [L, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]

theorem inverse (r : P) : (U (L r), V (L r)) = r := by
  rw [L_apply]
  ext <;> simp [U,V] <;> ring

theorem image : L '' Q = W := by
  ext z
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
    change 0 < u at hu
    change 0 < v at hv
    rw [L_apply]
    change u+v < u+3*v ∧ u+3*v < 3*(u+v)
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(U z,V z), ⟨div_pos (sub_pos.mpr h₂) (by norm_num : (0:ℝ)<2),
      div_pos (sub_pos.mpr h₁) (by norm_num : (0:ℝ)<2)⟩, ?_⟩
    rw [L_apply]
    ext <;> simp [U,V] <;> ring

theorem change_vars (g : P → ℝ) :
    (∫ z in W, g z) = ∫ r in Q, 2 * g (L r) := by
  have hi : Function.LeftInverse (fun z => (U z,V z)) L := inverse
  rw [← image, Q, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioi.prod measurableSet_Ioi) (fun r _ => (L.hasFDerivAt).hasFDerivWithinAt)
    hi.injective.injOn g]
  simp [jacobian]

private theorem chi {u : ℝ} (hu : 0 < u) :
    ChiSq.density 2 u = Real.exp (-(u/2))/2 := by
  unfold ChiSq.density ProbabilityTheory.gammaPDFReal
  rw [ite_eq_left hu.le]
  norm_num [Real.Gamma_one]
  ring_nf

/-- Weights 1, fst and snd give the three densities on W, extended by zero outside. -/
theorem densities (w φ : P → ℝ) :
    (∫ r in Q, w r * (ChiSq.density 2 r.1 * ChiSq.density 2 r.2) * φ (L r)) =
    ∫ z in W, w (U z,V z) * f z * φ z := by
  rw [change_vars]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) ?_
  intro r hr
  dsimp only
  rw [inverse, chi (show 0 < r.1 from hr.1), chi (show 0 < r.2 from hr.2), f, L_apply]
  simp only [add_div, neg_add, Real.exp_add]
  ring

def d (a : P) (g : P → ℝ) (z : P) := fderiv ℝ g z a

private theorem flux (g : P → ℝ) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ r in Q, d (1,0) g r) = -(∫ v in Ioi (0:ℝ), g (0,v)) ∧
    (∫ r in Q, d (0,1) g r) = -(∫ u in Ioi (0:ℝ), g (u,0)) := by
  have hi (a : P) : Integrable (d a g)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) :=
    ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ a)
  unfold Q
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ (hi (1,0)),
    integral_prod _ (hi (0,1)), ← integral_neg, ← integral_neg]
  constructor
  · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hl : Function.LeftInverse Prod.fst (fun u : ℝ => (u,v)) := fun _ => rfl
    have hc := hs.comp_isClosedEmbedding (hl.isClosedEmbedding continuous_fst (by fun_prop))
    refine Eq.trans ?_ (hc.integral_Ioi_deriv_eq (hg.comp (contDiff_id.prodMk contDiff_const)) 0)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact ((hg.differentiable (by norm_num) (u,v)).hasFDerivAt.comp_hasDerivAt u
      (HasDerivAt.prodMk (hasDerivAt_id' u) (hasDerivAt_const u v))).deriv.symm
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hl : Function.LeftInverse Prod.snd (fun v : ℝ => (u,v)) := fun _ => rfl
    have hc := hs.comp_isClosedEmbedding (hl.isClosedEmbedding continuous_snd (by fun_prop))
    refine Eq.trans ?_ (hc.integral_Ioi_deriv_eq (hg.comp (contDiff_const.prodMk contDiff_id)) 0)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    exact ((hg.differentiable (by norm_num) (u,v)).hasFDerivAt.comp_hasDerivAt v
      (HasDerivAt.prodMk (hasDerivAt_const v u) (hasDerivAt_id' v))).deriv.symm

/-- Ray parameters are x, not arclength. The factor 2 is the Jacobian. -/
theorem rays (g : P → ℝ) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ z in W, d (1,1) g z) = -2 * (∫ v in Ioi (0:ℝ), g (v,3*v)) ∧
    (∫ z in W, d (1,3) g z) = -2 * (∫ u in Ioi (0:ℝ), g (u,u)) := by
  have hi : Function.LeftInverse (fun z => (U z,V z)) L := inverse
  have h := flux (g ∘ L) (hg.comp L.contDiff)
    (hs.comp_isClosedEmbedding (hi.isClosedEmbedding
      (by unfold U V; fun_prop) L.continuous))
  have hd (a r : P) : d a (g ∘ L) r = d (L a) g (L r) := by
    unfold d
    rw [fderiv_comp r (hg.differentiable (by norm_num) _) (L.differentiable _), L.fderiv]
    rfl
  have h1 : L (1,0) = (1,1) := by norm_num [L_apply]
  have h2 : L (0,1) = (1,3) := by norm_num [L_apply]
  simp only [hd, h1, h2, Function.comp_apply] at h
  simp only [L_apply, zero_add, mul_zero, add_zero] at h
  rw [change_vars, change_vars, integral_const_mul, integral_const_mul]
  simp only [L_apply]
  rw [h.1, h.2, mul_neg, mul_neg, neg_mul, neg_mul]
  exact ⟨rfl,rfl⟩

private theorem cU : ContDiff ℝ 1 U :=
  ((contDiff_const.mul contDiff_fst).sub contDiff_snd).div_const _
private theorem cV : ContDiff ℝ 1 V :=
  (contDiff_snd.sub contDiff_fst).div_const _
theorem cf : ContDiff ℝ 1 f :=
  ((contDiff_fst.div_const _).neg.exp).div_const _

private theorem dm {g h : P → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (a z : P) : d a (fun t => g t * h t) z = d a g z * h z + g z * d a h z := by
  unfold d
  rw [fderiv_fun_mul (hg.differentiable (by norm_num) z) (hh.differentiable (by norm_num) z)]
  simp [mul_comm, add_comm]

private theorem du (a z : P) : d a U z = U a := by
  let l : P →L[ℝ] ℝ := (2:ℝ)⁻¹ • ((3:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ContinuousLinearMap.snd ℝ ℝ ℝ)
  have e : U = ⇑l := by funext r; simp [l,U]; ring
  rw [d, e, l.fderiv]

private theorem dv (a z : P) : d a V z = V a := by
  let l : P →L[ℝ] ℝ := (2:ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
    ContinuousLinearMap.fst ℝ ℝ ℝ)
  have e : V = ⇑l := by funext r; simp [l,V]; ring
  rw [d, e, l.fderiv]

private theorem df (a z : P) : d a f z = -(a.1/2) * f z := by
  let b := fun x : ℝ => Real.exp (-(x/2))/8
  have hb : HasDerivAt b (Real.exp (-(z.1/2)) * -(1/2) / 8) z.1 :=
    (((hasDerivAt_id' z.1).div_const 2).neg.exp).div_const 8
  change fderiv ℝ (b ∘ Prod.fst) z a = _
  rw [(hb.comp_hasFDerivAt z hasFDerivAt_fst).fderiv]
  simp [f]
  ring

/-- The two normal fluxes vanish separately. -/
theorem cancel {g : P → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ z in W, d (1,1) (fun t => U t * g t) z) = 0 ∧
    (∫ z in W, d (1,3) (fun t => V t * g t) z) = 0 := by
  constructor
  · rw [(rays _ (cU.mul hg) hs.mul_left).1]
    simp [U]
  · rw [(rays _ (cV.mul hg) hs.mul_left).2]
    simp [V]

variable {φ : P → ℝ} (hp : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
include hp hs

/-- Weak residuals of (3), with a₁ = a₂ = 1. -/
theorem eq3 :
    (∫ z in W, M₁ z * d (1,1) φ z + (f z - M₁ z/2) * φ z) = 0 ∧
    (∫ z in W, M₂ z * d (1,3) φ z + (f z - M₂ z/2) * φ z) = 0 := by
  have h := cancel (cf.mul hp) hs.mul_left
  constructor
  · refine Eq.trans ?_ h.1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [dm cU (cf.mul hp), dm cf hp, du, df, M₁]
    unfold U
    ring
  · refine Eq.trans ?_ h.2
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [dm cV (cf.mul hp), dm cf hp, dv, df, M₂]
    unfold V
    ring

/-- In the adjoint Euler operator the divergence contributes 2. -/
private theorem euler (w : P → ℝ) (hw : ContDiff ℝ 1 w) (he : ∀ z, d z w z = w z) :
    (∫ z in W, w z * f z * (d z φ z + (3-z.1/2) * φ z)) = 0 := by
  let g := fun z => w z * (f z * φ z)
  have hg : ContDiff ℝ 1 g := hw.mul (cf.mul hp)
  have sg : HasCompactSupport g := hs.mul_left.mul_left
  have h := cancel hg sg
  have hi {b : P → ℝ} (hb : ContDiff ℝ 1 b) (a : P) :
      IntegrableOn (d a (fun z => b z * g z)) W :=
    ((((hb.mul hg).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (sg.mul_left.fderiv_apply ℝ a)).integrableOn
  trans ∫ z in W, d (1,1) (fun t => U t * g t) z + d (1,3) (fun t => V t * g t) z
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hz : U z • ((1,1) : P) + V z • ((1,3) : P) = z := by
      ext <;> simp [U,V] <;> ring
    have hd : d z g z = U z * d (1,1) g z + V z * d (1,3) g z := by
      simpa only [map_add, map_smul, smul_eq_mul] using!
        (congrArg (fderiv ℝ g z) hz).symm
    have h1 : U (1,1) = 1 := by norm_num [U]
    have h2 : V (1,3) = 1 := by norm_num [V]
    simp only [dm cU hg, dm cV hg, du, dv, h1, h2]
    have hdz : d z g z = w z * (f z * φ z) +
        w z * (-(z.1/2) * f z * φ z + f z * d z φ z) := by
      simp only [g, dm hw (cf.mul hp), dm cf hp, he, df]
    linear_combination hd - hdz
  · rw [integral_add (hi cU _) (hi cV _), h.1, h.2, add_zero]

theorem eq9 :
    (∫ z in W, M₁ z * (d z φ z + (3-z.1/2) * φ z)) = 0 ∧
    (∫ z in W, M₂ z * (d z φ z + (3-z.1/2) * φ z)) = 0 :=
  ⟨euler hp hs U cU (fun z => du z z), euler hp hs V cV (fun z => dv z z)⟩

/-- The residual of D_(1,1) f + f/2 is a positive ray measure. -/
theorem boundary :
    (∫ z in W, f z * (φ z / 2 - d (1,1) φ z)) =
      2 * ∫ v in Ioi (0:ℝ), f (v,3*v) * φ (v,3*v) := by
  have h := (rays _ (cf.mul hp) hs.mul_left).1
  rw [← neg_neg (2 * _), ← neg_mul, ← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dm cf hp, df]
  ring

omit hp hs in
theorem detected : ∃ ψ : P → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    0 < ∫ z in W, f z * (ψ z / 2 - d (1,1) ψ z) := by
  let b : ContDiffBump ((1,3) : P) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  rw [boundary (show ContDiff ℝ 1 b from b.contDiff) b.hasCompactSupport]
  apply mul_pos (by norm_num)
  let r := fun v : ℝ => (v,3*v)
  let j := fun v => f (r v) * b (r v)
  have hl : Function.LeftInverse Prod.fst r := fun _ => rfl
  have hr : Continuous r := continuous_id.prodMk (continuous_const.mul continuous_id)
  have hc : Continuous j := (cf.continuous.comp hr).mul (b.continuous.comp hr)
  have hk : HasCompactSupport j :=
    (b.hasCompactSupport.comp_isClosedEmbedding (hl.isClosedEmbedding continuous_fst hr)).mul_left
  have hn : 0 ≤ j := fun v => mul_nonneg (by unfold f; positivity) b.nonneg
  rw [integral_pos_iff_support_of_nonneg hn (hc.integrable_of_hasCompactSupport hk).integrableOn,
    Measure.restrict_apply hc.isOpen_support.measurableSet]
  refine (hc.isOpen_support.inter isOpen_Ioi).measure_pos _ ⟨1, ?_, by norm_num⟩
  have hb : b (r 1) = 1 := by
    apply b.one_of_mem_closedBall
    simp [r, b]
  simp [Function.mem_support, j, hb, f, Real.exp_ne_zero]

omit hp hs in
/-- Omitting the ray would give the wrong distribution on the full plane. -/
theorem weak_ne_interior :
    weak (1,1) (regular (complex_local (cf.continuous.locallyIntegrable
      (μ := volume.restrict W)))) ≠
    regular (complex_local (show LocallyIntegrable (fun z => -(f z / 2)) (volume.restrict W)
      from (cf.continuous.div_const 2).neg.locallyIntegrable)) := by
  obtain ⟨ψ, hc, hk, hpos⟩ := detected
  intro e
  have hp := congrArg (fun T => pair T (complexTest hc hk)) e
  rw [real_weak_pair (cf.continuous.locallyIntegrable (μ := volume.restrict W)),
    real_pair ((cf.continuous.div_const 2).neg.locallyIntegrable (μ := volume.restrict W)), ← Complex.ofReal_neg, Complex.ofReal_inj] at hp
  have hi : IntegrableOn (fun z => d (1,1) ψ z * f z) W :=
    ((((hc.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      cf.continuous).integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ ((1,1) : P)).mul_right)).integrableOn
  have hj : IntegrableOn (fun z => ψ z * -(f z / 2)) W :=
    ((hc.continuous.mul (cf.continuous.div_const 2).neg).integrable_of_hasCompactSupport
      hk.mul_right).integrableOn
  have hzero : (∫ z in W, f z * (ψ z / 2 - d (1,1) ψ z)) = 0 := by
    trans -(∫ z in W, d (1,1) ψ z * f z + ψ z * -(f z / 2))
    · rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      ring
    simp only [Pi.neg_apply] at hp
    rw [integral_add hi hj, ← hp]
    unfold d
    rw [add_neg_cancel, neg_zero]
  exact hpos.ne' hzero

end HGM.T5.BoundaryExample
