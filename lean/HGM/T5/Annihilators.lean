module

public import HGM.T5.Weights
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! Equation (6) on the full space. The chart maps (s,t,w) to (x,y,w).
The threshold derivatives use the two face integrals from GC1. The remaining
directions use Gaussian integration by parts on each fixed (s,t) fiber. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
namespace HGM.T5.GA

abbrev P := ℝ × ℝ
abbrev A (E : Type) := P × E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def shift (q : E → P) (z : A E) : A E := (z.1 + q z.2, z.2)

def chart {q : E → P} (h : ContDiff ℝ ∞ q) : A E ≃ₜ A E where
  toFun := shift q
  invFun := shift (-q)
  left_inv z := by simp [shift]
  right_inv z := by simp [shift]
  continuous_toFun := (continuous_fst.add (h.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add (h.neg.continuous.comp continuous_snd)).prodMk continuous_snd

variable {q : E → P} (h : ContDiff ℝ ∞ q)
include h in
omit [FiniteDimensional ℝ E] in
theorem smooth_shift : ContDiff ℝ ∞ (shift q) :=
  (contDiff_fst.add (h.comp contDiff_snd)).prodMk contDiff_snd

include h in
omit [FiniteDimensional ℝ E] in
theorem dshift (z u : A E) :
    fderiv ℝ (shift q) z u = (u.1 + fderiv ℝ q z.2 u.2, u.2) := by
  have a := (ContinuousLinearMap.fst ℝ P E).hasFDerivAt (x := z)
  have b := (ContinuousLinearMap.snd ℝ P E).hasFDerivAt (x := z)
  rw [show fderiv ℝ (shift q) z = _ from
    ((a.add (((h.differentiable (by simp)) z.2).hasFDerivAt.comp z b)).prodMk b).fderiv]
  rfl

include h in
theorem jacobian (z : A E) : (fderiv ℝ (shift q) z).det = 1 := by
  let b := Module.finBasis ℝ P
  let c := Module.finBasis ℝ E
  let L := (fderiv ℝ (shift q) z).toLinearMap
  change LinearMap.det L = 1
  rw [← LinearMap.det_toMatrix (b.prod c)]
  have he : LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks 1 (LinearMap.toMatrix c b (fderiv ℝ q z.2).toLinearMap) 0 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, L, dshift h, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]

include h in
theorem inverse_chart (z : A E) :
    shift (-q) (shift q z) = z ∧ shift q (shift (-q) z) = z ∧
      (fderiv ℝ (shift (-q)) z).det = 1 :=
  ⟨(chart h).left_inv z, (chart h).right_inv z, jacobian h.neg z⟩

def pull (φ : Test (A E)) : Test (A E) :=
  ⟨φ.val ∘ shift q, (smooth φ).comp (smooth_shift h), (compact φ).comp_homeomorph (chart h)⟩

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]


def rho (w : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) *
    Complex.exp (Complex.ofRealCLM ⟪w,w⟫ * (-1/2))

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
omit [FiniteDimensional ℝ E] in
theorem rho_smooth : ContDiff ℝ ∞ (rho (E := E)) :=
  contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
    (contDiff_id.inner ℝ contDiff_id)).mul contDiff_const).cexp)

def density (q : E → P) : A E → ℂ :=
  {z : A E | q z.2 ≤ z.1}.indicator (fun z => rho z.2)

include h in
theorem local_u : LocallyIntegrable (density q) volume :=
  ((rho_smooth.continuous.comp continuous_snd).locallyIntegrable).indicator
    (measurableSet_le (h.continuous.measurable.comp measurable_snd) measurable_fst)

def u := regular (local_u h)

abbrev quadrant : Measure P := volume.restrict (Ici 0)
abbrev μ (E : Type) [MeasureSpace E] := quadrant.prod (volume : Measure E)

theorem pairing (φ : Test (A E)) :
    pair (u h) φ = ∫ z, (pull h φ).val z * rho z.2 ∂μ E := by
  rw [u, regular_pair]
  have : Measure.IsAddHaarMeasure (volume : Measure (A E)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    apply Measure.prod.instIsAddHaarMeasure
  have hi := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (A E)) MeasurableSet.univ
    (fun z _ => ((smooth_shift h).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (show InjOn (shift q) univ from (chart h).injective.injOn)
    (fun z => φ.val z * density q z)
  rw [image_univ, show range (shift q) = univ from (chart h).surjective.range_eq,
    setIntegral_univ, setIntegral_univ] at hi
  rw [hi, μ, quadrant, ← Measure.restrict_univ (μ := (volume : Measure E)),
    Measure.prod_restrict, ← Measure.volume_eq_prod, ← integral_indicator
      (measurableSet_Ici.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards with z
  simp [jacobian h, density, indicator, pull, shift, show (q z.2 ≤ z.1 + q z.2) ↔ 0 ≤ z.1 by
    change (_ ≤ z.1.1 + _ ∧ _ ≤ z.1.2 + _) ↔ (0 ≤ z.1.1 ∧ 0 ≤ z.1.2)
    simp]

theorem integrable (φ : Test (A E)) :
    Integrable (fun z => φ.val z * rho z.2) (μ E) :=
  ((smooth φ).continuous.mul (rho_smooth.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
    (compact φ).mul_right

def slice (φ : Test (A E)) (w : E) : Test P :=
  ⟨fun p => φ.val (p,w), (smooth φ).comp (contDiff_id.prodMk contDiff_const),
    (compact φ).comp_isClosedEmbedding
      ((show Function.LeftInverse Prod.fst (fun p : P => (p,w)) from fun _ => rfl).isClosedEmbedding
        continuous_fst (continuous_id.prodMk continuous_const))⟩

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem slice_D (φ : Test (A E)) (w : E) (v : P) :
    slice (pull h (D (v,0) φ)) w = D v (slice (pull h φ) w) := by
  apply Subtype.ext
  funext p
  let i := fun t : P => (t,w)
  have di : HasFDerivAt i (ContinuousLinearMap.inl ℝ P E) p :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  change fderiv ℝ φ.val (shift q (p,w)) (v,0) = fderiv ℝ (φ.val ∘ shift q ∘ i) p v
  rw [fderiv_comp p ((smooth φ).differentiable (by simp) _)
    (((smooth_shift h).differentiable (by simp) _).comp p di.differentiableAt),
    fderiv_comp p ((smooth_shift h).differentiable (by simp) _) di.differentiableAt, di.fderiv]
  simp [dshift h, i]


theorem boundary (v : P) (ψ : Test (A E))
    (hz : ∀ w, Weights.H (D v (slice (pull h ψ) w)) 0 = 0) :
    pair (weak (v,0) (u h)) ψ = 0 := by
  rw [weak_pair, pairing, integral_prod_symm _ (integrable _)]
  suffices ∀ w : E, (∫ p, (pull h (D (v,0) ψ)).val (p,w) * rho w ∂quadrant) = 0 by
    simp only [this, integral_zero, neg_zero]
  intro w
  rw [integral_mul_const]
  change Weights.H (slice (pull h (D (v,0) ψ)) w) 0 * _ = _
  rw [slice_D, hz, zero_mul]

def slack (q : E → P) (l : P →L[ℝ] ℝ) (z : A E) : ℂ :=
  Complex.ofRealCLM (l (z.1 - q z.2))

include h in
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
omit [FiniteDimensional ℝ E] in
theorem slack_smooth (l : P →L[ℝ] ℝ) : ContDiff ℝ ∞ (slack q l) :=
  Complex.ofRealCLM.contDiff.comp (l.contDiff.comp (contDiff_fst.sub (h.comp contDiff_snd)))

theorem Lx : mult (slack_smooth h (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (weak (Weights.ex,0) (u h)) = 0 := by
  apply pair_ext
  intro φ
  rw [mult_pair]
  apply boundary
  intro w
  rw [Weights.H_x]
  simp [slice, pull, shift, M, slack]

theorem Ly : mult (slack_smooth h (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (weak (Weights.ey,0) (u h)) = 0 := by
  apply pair_ext
  intro φ
  rw [mult_pair]
  apply boundary
  intro w
  rw [Weights.H_y]
  simp [slice, pull, shift, M, slack]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
omit [FiniteDimensional ℝ E] in
theorem drho (w v : E) :
    fderiv ℝ rho w v = -(⟪w,v⟫ : ℂ) * rho w := by
  have a := hasFDerivAt_id (𝕜 := ℝ) w
  have b := (Complex.ofRealCLM.hasFDerivAt.comp w (a.inner ℝ a)).mul_const (-1/2)
  unfold rho
  erw [show fderiv ℝ (rho (E := E)) w = _ from (b.cexp.const_mul (↑((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) : ℂ)).fderiv]
  simp [fderivInnerCLM_apply, real_inner_comm v w]
  ring


def fiber (φ : Test (A E)) (p : P) : Test E :=
  ⟨fun w => φ.val (p,w), (smooth φ).comp (contDiff_const.prodMk contDiff_id),
    (compact φ).comp_isClosedEmbedding
      ((show Function.LeftInverse Prod.snd (fun w : E => (p,w)) from fun _ => rfl).isClosedEmbedding
        continuous_snd (continuous_const.prodMk continuous_id))⟩

theorem gaussian (ψ : Test E) (v : E) :
    (∫ w, fderiv ℝ ψ.val w v * rho w) = ∫ w, (⟪w,v⟫ : ℂ) * ψ.val w * rho w := by
  have hr : ContDiff ℝ ∞ (rho (E := E)) := rho_smooth
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := ψ.val) (g := rho) (v := v)
    (((dsmooth (smooth ψ) v).continuous.mul hr.continuous).integrable_of_hasCompactSupport
      ((compact ψ).fderiv_apply ℝ v).mul_right)
    (((smooth ψ).continuous.mul (dsmooth hr v).continuous).integrable_of_hasCompactSupport
      (compact ψ).mul_right)
    (((smooth ψ).continuous.mul hr.continuous).integrable_of_hasCompactSupport (compact ψ).mul_right)
    (fun x _ => (smooth ψ).differentiable (by simp) x) (fun x _ => hr.differentiable (by simp) x)
  have hn := congrArg Neg.neg he
  rw [neg_neg] at hn
  rw [← hn, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  rw [drho]
  ring

def lift (l : E →L[ℝ] ℝ) := l.comp (ContinuousLinearMap.snd ℝ P E)
def score (v : E) := lift (innerSL ℝ v)

theorem transport (φ ψ : Test (A E)) (v : E)
    (ht : ∀ z, ψ.val z = fderiv ℝ φ.val z (fderiv ℝ q z.2 v, v)) :
    pair (u h) ψ = pair (coord (score v) (u h)) φ := by
  rw [coord, mult_pair, pairing, pairing, integral_prod _ (integrable _),
    integral_prod _ (integrable _)]
  apply integral_congr_ae
  filter_upwards with p
  have hf (w : E) : fderiv ℝ (fiber (pull h φ) p).val w v =
      (pull h ψ).val (p,w) := by
    let i := fun t : E => (p,t)
    have di : HasFDerivAt i (ContinuousLinearMap.inr ℝ P E) w :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    change fderiv ℝ (φ.val ∘ shift q ∘ i) w v = ψ.val (shift q (p,w))
    rw [ht, fderiv_comp w ((smooth φ).differentiable (by simp) _)
      (((smooth_shift h).differentiable (by simp) _).comp w di.differentiableAt),
      fderiv_comp w ((smooth_shift h).differentiable (by simp) _) di.differentiableAt, di.fderiv]
    simp [dshift h, i]
    rfl
  have hg := gaussian (fiber (pull h φ) p) v
  simp_rw [hf] at hg
  rw [hg]
  simp [pull, fiber, score, lift, M, shift, real_inner_comm v]


theorem tangent (v : E) (a b : E →L[ℝ] ℝ)
    (grad : ∀ w, fderiv ℝ q w v = (a w,b w)) :
    weak (0,v) (u h) + coord (lift a) (weak (Weights.ex,0) (u h)) +
      coord (lift b) (weak (Weights.ey,0) (u h)) + coord (score v) (u h) = 0 := by
  have comm (l : E →L[ℝ] ℝ) (d : P) :
      coord (lift l) (weak (d,0) (u h)) = weak (d,0) (coord (lift l) (u h)) := by
    have e := weyl (d,0) (lift l) (u h)
    simp [lift] at e
    exact (sub_eq_zero.mp e).symm
  rw [comm, comm]
  apply pair_ext
  intro φ
  let X := M (Complex.ofRealCLM.comp (lift a)).contDiff (D (Weights.ex,0) φ)
  let Y := M (Complex.ofRealCLM.comp (lift b)).contDiff (D (Weights.ey,0) φ)
  have he := transport h φ (D (0,v) φ + X + Y) v (by
    intro z
    rw [grad]
    have hd : ((a z.2,b z.2),v) = ((0,v) : A E) +
        a z.2 • (Weights.ex, (0:E)) + b z.2 • (Weights.ey, (0:E)) := by
      ext <;> simp [Weights.ex, Weights.ey]
    rw [hd, map_add, map_add, map_smul, map_smul]
    simp only [Complex.real_smul]
    rfl)
  change -pair (u h) (D (0,v) φ) + -pair (u h) X + -pair (u h) Y +
    pair (coord (score v) (u h)) φ = 0
  rw [← he, pair, pair, pair, pair, map_add, map_add]
  abel

def forms (B C : E →L[ℝ] E) (w : E) : P := (⟪w,B w⟫, ⟪w,C w⟫)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem forms_smooth (B C : E →L[ℝ] E) : ContDiff ℝ ∞ (forms B C) :=
  (contDiff_id.inner ℝ B.contDiff).prodMk (contDiff_id.inner ℝ C.contDiff)

def gradForm (B : E →L[ℝ] E) (v : E) := (2:ℝ) • (innerSL ℝ v).comp B

theorem Lw (B C : E →L[ℝ] E) (hB : B.toLinearMap.IsSymmetric)
    (hC : C.toLinearMap.IsSymmetric) (v : E) :
    let T := u (forms_smooth B C)
    weak (0,v) T + coord (lift (gradForm B v)) (weak (Weights.ex,0) T) +
      coord (lift (gradForm C v)) (weak (Weights.ey,0) T) + coord (score v) T = 0 := by
  apply tangent
  intro w
  have a := hasFDerivAt_id (𝕜 := ℝ) w
  have d := (a.inner ℝ B.hasFDerivAt).prodMk (a.inner ℝ C.hasFDerivAt)
  rw [show fderiv ℝ (forms B C) w = _ from d.fderiv]
  have eb : ⟪w,B v⟫ = ⟪v,B w⟫ := (hB w v).symm.trans (real_inner_comm _ _)
  have ec : ⟪w,C v⟫ = ⟪v,C w⟫ := (hC w v).symm.trans (real_inner_comm _ _)
  simp [gradForm, fderivInnerCLM_apply, eb, ec, two_mul]


/-- Equation (6) with the first form equal to the squared Euclidean norm.
Taking v to be a coordinate vector gives the corresponding generator. -/
theorem equation6 (B : E →L[ℝ] E) (hB : B.toLinearMap.IsSymmetric) (v : E) :
    let hf := forms_smooth (ContinuousLinearMap.id ℝ E) B
    let T := u hf
    mult (slack_smooth hf (ContinuousLinearMap.fst ℝ ℝ ℝ)) (weak (Weights.ex,0) T) = 0 ∧
    mult (slack_smooth hf (ContinuousLinearMap.snd ℝ ℝ ℝ)) (weak (Weights.ey,0) T) = 0 ∧
    weak (0,v) T + coord (lift ((2:ℝ) • innerSL ℝ v)) (weak (Weights.ex,0) T) +
      coord (lift (gradForm B v)) (weak (Weights.ey,0) T) + coord (score v) T = 0 :=
  ⟨Lx _, Ly _, Lw (ContinuousLinearMap.id ℝ E) B (fun _ _ => rfl) hB v⟩

end HGM.T5.GA
