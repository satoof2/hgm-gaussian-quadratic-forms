module

public import HGM.T5.Annihilators

@[expose] public section

/-! T5, line 287. The distribution in the new variables is GA.u for zero shift. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
namespace HGM.T5.GA

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem quadratic_chart (B C : E →L[ℝ] E) (z : A E) :
    let q := forms B C
    shift (-q) z = ((z.1.1 - ⟪z.2,B z.2⟫, z.1.2 - ⟪z.2,C z.2⟫), z.2) ∧
    shift (-q) (shift q z) = z ∧ shift q (shift (-q) z) = z ∧
    (fderiv ℝ (shift q) z).det = 1 ∧ (fderiv ℝ (shift (-q)) z).det = 1 := by
  obtain ⟨a,b,c⟩ := inverse_chart (forms_smooth B C) z
  exact ⟨by simp [shift, forms, sub_eq_add_neg]; rfl, a,b,jacobian (forms_smooth B C) z,c⟩

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def productU := u (q := (0 : E → P)) contDiff_const

theorem product_pair (ψ : Test (A E)) :
    pair productU ψ = ∫ z, ψ.val z * rho z.2 ∂μ E := by
  rw [productU, pairing]
  simp [pull, shift]

theorem transformed_pair {q : E → P} (h : ContDiff ℝ ∞ q) (φ : Test (A E)) :
    pair (u h) φ = pair productU (pull h φ) := by
  rw [product_pair, pairing]

/-- The derivative is a face measure, with no restriction on the test at the corner. -/
theorem face_pair (d : P) (ψ : Test (A E)) :
    pair (weak (d,0) productU) ψ =
      -∫ w, Weights.H (D d (slice ψ w)) 0 * rho w := by
  rw [weak_pair, product_pair, integral_prod_symm _ (integrable _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [integral_mul_const]
  have e := slice_D (q := (0 : E → P)) contDiff_const ψ w d
  have idpull (φ : Test (A E)) : pull (q := (0 : E → P)) contDiff_const φ = φ := by
    apply Subtype.ext
    funext z
    simp [pull, shift]
  rw [idpull, idpull] at e
  rw [← e]
  rfl

def threshold (l : P →L[ℝ] ℝ) := l.comp (ContinuousLinearMap.fst ℝ P E)

theorem delta_faces :
    let T := productU (E := E)
    coord (threshold (ContinuousLinearMap.fst ℝ ℝ ℝ)) (weak (Weights.ex,0) T) = 0 ∧
    coord (threshold (ContinuousLinearMap.snd ℝ ℝ ℝ)) (weak (Weights.ey,0) T) = 0 := by
  constructor
  · apply pair_ext
    intro ψ
    rw [coord, mult_pair, face_pair]
    simp [Weights.H_x, slice, M, threshold]
    rfl
  · apply pair_ext
    intro ψ
    rw [coord, mult_pair, face_pair]
    simp [Weights.H_y, slice, M, threshold]
    rfl

theorem transformed_operators (v : E) :
    let T := productU (E := E)
    coord (threshold (ContinuousLinearMap.fst ℝ ℝ ℝ)) (weak (Weights.ex,0) T) = 0 ∧
    coord (threshold (ContinuousLinearMap.snd ℝ ℝ ℝ)) (weak (Weights.ey,0) T) = 0 ∧
    weak (0,v) T + coord (score v) T = 0 := by
  refine ⟨delta_faces.1, delta_faces.2, ?_⟩
  apply pair_ext
  intro ψ
  change -pair productU (D (0,v) ψ) + pair (coord (score v) productU) ψ = 0
  have e := transport (q := (0 : E → P)) contDiff_const ψ (D (0,v) ψ) v (by
    intro z
    simp [D])
  exact neg_add_eq_zero.mpr e

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem pull_threshold {q : E → P} (h : ContDiff ℝ ∞ q) (l : P →L[ℝ] ℝ)
    (d : P) (φ : Test (A E)) :
    pull h (D (d,0) (M (slack_smooth h l) φ)) =
      D (d,0) (M (Complex.ofRealCLM.comp (threshold l)).contDiff (pull h φ)) := by
  have e : pull h (M (slack_smooth h l) φ) =
      M (Complex.ofRealCLM.comp (threshold l)).contDiff (pull h φ) := by
    apply Subtype.ext
    funext z
    simp [pull, M, slack, threshold, shift]
  rw [← e]
  generalize M (slack_smooth h l) φ = ψ
  apply Subtype.ext
  funext z
  change fderiv ℝ ψ.val (shift q z) (d,0) = fderiv ℝ (ψ.val ∘ shift q) z (d,0)
  rw [fderiv_comp z ((smooth ψ).differentiable (by simp) _)
    ((smooth_shift h).differentiable (by simp) _)]
  simp [dshift h]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem pull_tangent (B C : E →L[ℝ] E) (hB : B.toLinearMap.IsSymmetric)
    (hC : C.toLinearMap.IsSymmetric) (v : E) (φ : Test (A E)) (z : A E) :
    (D (0,v) (pull (forms_smooth B C) φ)).val z =
      fderiv ℝ φ.val (shift (forms B C) z)
        ((gradForm B v z.2, gradForm C v z.2), v) := by
  change fderiv ℝ (φ.val ∘ shift (forms B C)) z (0,v) = _
  rw [fderiv_comp z ((smooth φ).differentiable (by simp) _)
    ((smooth_shift (forms_smooth B C)).differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, dshift (forms_smooth B C)]
  suffices fderiv ℝ (forms B C) z.2 v = (gradForm B v z.2, gradForm C v z.2) by
    simp [this]
  generalize z.2 = w
  have a := hasFDerivAt_id (𝕜 := ℝ) w
  have d := (a.inner ℝ B.hasFDerivAt).prodMk (a.inner ℝ C.hasFDerivAt)
  rw [show fderiv ℝ (forms B C) w = _ from d.fderiv]
  have eb : ⟪w,B v⟫ = ⟪v,B w⟫ := (hB w v).symm.trans (real_inner_comm _ _)
  have ec : ⟪w,C v⟫ = ⟪v,C w⟫ := (hC w v).symm.trans (real_inner_comm _ _)
  simp [gradForm, fderivInnerCLM_apply, eb, ec, two_mul]
end HGM.T5.GA
