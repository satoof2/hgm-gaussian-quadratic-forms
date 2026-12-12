module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace HGM.T5
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex tests, with real derivatives in the ambient vector space. -/
def tests (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c f hf => by
    change ContDiff ℝ ∞ (fun x => c * f x) ∧ HasCompactSupport (fun x => c * f x)
    exact ⟨contDiff_const.mul hf.1, hf.2.comp_left (g := (c * ·)) (mul_zero c)⟩

abbrev Test (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(tests E)

theorem smooth (φ : Test E) : ContDiff ℝ ∞ φ.val := And.left φ.property
theorem compact (φ : Test E) : HasCompactSupport φ.val := And.right φ.property

theorem dsmooth {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ a x v) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

def D (v : E) : Test E →ₗ[ℂ] Test E where
  toFun φ := ⟨fun x => fderiv ℝ φ.val x v, dsmooth (smooth φ) v,
    (compact φ).fderiv_apply ℝ v⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (φ.val + ψ.val) x v = _
    rw [fderiv_add ((smooth φ).differentiable (by simp) x)
      ((smooth ψ).differentiable (by simp) x)]
    rfl
  map_smul' c φ := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (c • φ.val) x v = _
    rw [fderiv_const_smul ((smooth φ).differentiable (by simp) x)]
    rfl

def M {a : E → ℂ} (ha : ContDiff ℝ ∞ a) : Test E →ₗ[ℂ] Test E where
  toFun φ := ⟨fun x => a x * φ.val x, ha.mul (smooth φ), (compact φ).mul_left⟩
  map_add' φ ψ := Subtype.ext (funext fun x => mul_add (a x) (φ.val x) (ψ.val x))
  map_smul' c φ := Subtype.ext (funext fun x => mul_left_comm (a x) c (φ.val x))

theorem D_mul {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (v : E) (φ : Test E) :
    D v (M ha φ) = M (dsmooth ha v) φ + M ha (D v φ) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun t => a t * φ.val t) x v =
    fderiv ℝ a x v * φ.val x + a x * fderiv ℝ φ.val x v
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) ((smooth φ).differentiable (by simp) x)]
  simp [mul_comm, add_comm]

theorem D_comm (v w : E) (φ : Test E) : D v (D w φ) = D w (D v φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ.val) := (smooth φ).fderiv_right (by simp)
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun t => fderiv ℝ φ.val t w) x v =
    fderiv ℝ (fun t => fderiv ℝ φ.val t v) x w
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const w),
      fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const v)]
  simpa using ((smooth φ).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w

/-- Uniform convergence to zero of each fixed iterated directional derivative. -/
def Small (K : Set E) : ℕ → (ℕ → Test E) → Prop
  | 0, φ => ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ K, ‖(φ n).val x‖ ≤ c n
  | n+1, φ => Small K n φ ∧ ∀ v, Small K n (fun j => D v (φ j))

def Null (φ : ℕ → Test E) : Prop :=
  ∃ K : Set E, IsCompact K ∧ (∀ j, tsupport (φ j).val ⊆ K) ∧ ∀ n, Small K n φ

private theorem small_add {K : Set E} {n : ℕ} {φ ψ : ℕ → Test E}
    (h : Small K n φ) (g : Small K n ψ) : Small K n (fun j => φ j + ψ j) := by
  induction n generalizing φ ψ with
  | zero =>
    obtain ⟨c,hc,bc⟩ := h
    obtain ⟨d,hd,bd⟩ := g
    exact ⟨fun j => c j + d j, by simpa using hc.add hd,
      fun j x hx => (norm_add_le _ _).trans (add_le_add (bc j x hx) (bd j x hx))⟩
  | succ n ih =>
    rw [Small] at h g ⊢
    exact ⟨ih h.1 g.1, fun v => by simp only [map_add]; exact ih (h.2 v) (g.2 v)⟩

private theorem small_mul {K : Set E} (hk : IsCompact K) {n : ℕ} {φ : ℕ → Test E}
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (h : Small K n φ) :
    Small K n (fun j => M ha (φ j)) := by
  induction n generalizing φ a with
  | zero =>
    obtain ⟨c,hc,bc⟩ := h
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ha.continuous.continuousOn
    refine ⟨fun j => C * c j, by simpa using hc.const_mul C, ?_⟩
    intro j x hx
    change ‖a x * (φ j).val x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC x hx) (bc j x hx) (norm_nonneg _) ((norm_nonneg _).trans (hC x hx))
  | succ n ih =>
    rw [Small] at h ⊢
    refine ⟨ih ha h.1, fun v => ?_⟩
    simp only [D_mul]
    exact small_add (ih _ h.1) (ih _ (h.2 v))

theorem Null.deriv {φ : ℕ → Test E} (h : Null φ) (v : E) : Null (fun j => D v (φ j)) := by
  obtain ⟨K,hk,hs,hc⟩ := h
  refine ⟨K,hk,fun j => ?_,fun n => (hc (n+1)).2 v⟩
  apply Subset.trans _ ((tsupport_fderiv_subset ℝ).trans (hs j))
  apply closure_mono
  intro x hx he
  exact hx (by change fderiv ℝ (φ j).val x v = 0; rw [show fderiv ℝ (φ j).val x = 0 from he]; rfl)

theorem Null.mul {φ : ℕ → Test E} (h : Null φ) {a : E → ℂ} (ha : ContDiff ℝ ∞ a) :
    Null (fun j => M ha (φ j)) := by
  obtain ⟨K,hk,hs,hc⟩ := h
  exact ⟨K,hk,fun j => (tsupport_mul_subset_right (f := a)).trans (hs j),
    fun n => small_mul hk ha (hc n)⟩

/-- Sequential continuity on tests supported in each fixed compact set. -/
def distributions (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℂ (Test E →ₗ[ℂ] ℂ) where
  carrier := {T | ∀ φ : ℕ → Test E, Null φ → Tendsto (fun j => T (φ j)) atTop (𝓝 0)}
  zero_mem' := fun _ _ => tendsto_const_nhds
  add_mem' := fun hf hg φ h => by simpa using (hf φ h).add (hg φ h)
  smul_mem' := fun c _ hf φ h => by simpa using (hf φ h).const_mul c

abbrev Dist (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(distributions E)

def pair (T : Dist E) (φ : Test E) : ℂ := T.val φ

theorem pair_ext {S T : Dist E} (h : ∀ φ, pair S φ = pair T φ) : S = T :=
  Subtype.ext (LinearMap.ext h)

def weak (v : E) : Dist E →ₗ[ℂ] Dist E where
  toFun T := ⟨-(T.val.comp (D v)), fun φ h => by
    simpa using (T.property _ (h.deriv v)).neg⟩
  map_add' S T := pair_ext fun φ => neg_add (S.val (D v φ)) (T.val (D v φ))
  map_smul' c T := pair_ext fun φ => (mul_neg c (T.val (D v φ))).symm

def mult {a : E → ℂ} (ha : ContDiff ℝ ∞ a) : Dist E →ₗ[ℂ] Dist E where
  toFun T := ⟨T.val.comp (M ha), fun _ h => T.property _ (h.mul ha)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weak_pair (v : E) (T : Dist E) (φ : Test E) :
    pair (weak v T) φ = -pair T (D v φ) := rfl

theorem mult_pair {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (T : Dist E) (φ : Test E) :
    pair (mult ha T) φ = pair T (M ha φ) := rfl

theorem weak_comm (v w : E) (T : Dist E) : weak v (weak w T) = weak w (weak v T) := by
  apply pair_ext
  intro φ
  simp only [weak_pair, D_comm v w]

theorem mult_comm {a b : E → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (T : Dist E) :
    mult ha (mult hb T) = mult hb (mult ha T) := by
  apply pair_ext
  intro φ
  have e : M hb (M ha φ) = M ha (M hb φ) :=
    Subtype.ext (funext fun x => mul_left_comm (b x) (a x) (φ.val x))
  simp only [mult_pair, e]

theorem leibniz {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (v : E) (T : Dist E) :
    weak v (mult ha T) = mult ha (weak v T) + mult (dsmooth ha v) T := by
  apply pair_ext
  intro φ
  change -T.val (M ha (D v φ)) = -T.val (D v (M ha φ)) + T.val (M (dsmooth ha v) φ)
  rw [D_mul, map_add]
  abel

/-- A coordinate is any real continuous linear form. -/
def coord (l : E →L[ℝ] ℝ) : Dist E →ₗ[ℂ] Dist E :=
  mult (Complex.ofRealCLM.comp l).contDiff

theorem weyl (v : E) (l : E →L[ℝ] ℝ) (T : Dist E) :
    weak v (coord l T) - coord l (weak v T) = (l v : ℂ) • T := by
  unfold coord
  rw [leibniz, add_sub_cancel_left]
  apply pair_ext
  intro φ
  rw [mult_pair]
  have e : M (dsmooth (Complex.ofRealCLM.comp l).contDiff v) φ = (l v : ℂ) • φ := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (Complex.ofRealCLM.comp l) x v * φ.val x = _
    rw [(Complex.ofRealCLM.comp l).hasFDerivAt.fderiv]
    rfl
  rw [e, pair, map_smul]
  rfl

theorem coord_pair (l : E →L[ℝ] ℝ) (T : Dist E) (φ : Test E) :
    pair (coord l T) φ = pair T (M (Complex.ofRealCLM.comp l).contDiff φ) := rfl

def complexTest {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Test E :=
  ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp hf,
    hs.comp_left (g := Complex.ofRealCLM) (map_zero _)⟩

theorem D_complexTest {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (v x : E) : (D v (complexTest hf hs)).val x = (fderiv ℝ f x v : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x
    ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv]
  rfl

/-- Complex linear identities can be checked on real tests. -/
theorem real_ext {S T : Dist E}
    (h : ∀ (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f),
      pair S (complexTest hf hs) = pair T (complexTest hf hs)) : S = T := by
  apply pair_ext
  intro φ
  let part (l : ℂ →L[ℝ] ℝ) := complexTest (l.contDiff.comp (smooth φ))
    ((compact φ).comp_left (map_zero l))
  have e : φ = part Complex.reCLM + Complex.I • part Complex.imCLM := by
    apply Subtype.ext
    funext x
    change φ.val x = ((φ.val x).re : ℂ) + Complex.I * ((φ.val x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have eq (l : ℂ →L[ℝ] ℝ) : S.val (part l) = T.val (part l) := h _ _ _
  rw [e]
  simp only [pair, map_add, map_smul, eq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {f g : E → ℂ}

theorem test_integrable (hf : LocallyIntegrable f μ) (φ : Test E) :
    Integrable (fun x => φ.val x * f x) μ := by
  have hn : LocallyIntegrable (fun x => ‖f x‖) μ := by
    intro x
    obtain ⟨s,hs,h⟩ := hf x
    exact ⟨s,hs,h.norm⟩
  have hi := hn.integrable_smul_right_of_hasCompactSupport (smooth φ).continuous (compact φ)
  apply hi.mono ((smooth φ).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by simp [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem null_integral (hf : LocallyIntegrable f μ) {φ : ℕ → Test E} (h : Null φ) :
    Tendsto (fun j => ∫ x, (φ j).val x * f x ∂μ) atTop (𝓝 0) := by
  obtain ⟨K,hk,hs,hc⟩ := h
  obtain ⟨c,ht,hb⟩ := hc 0
  have hi := (hf.integrableOn_isCompact hk).norm
  apply squeeze_zero_norm (a := fun j => c j * ∫ x in K, ‖f x‖ ∂μ)
  · intro j
    have e : ∀ x, x ∉ K → (φ j).val x * f x = 0 := by
      intro x hx
      exact mul_eq_zero_of_left (by
        by_contra hn
        exact hx (hs j (subset_closure hn))) _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero e, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb j x hx) (norm_nonneg _)
  · simpa using ht.mul_const (∫ x in K, ‖f x‖ ∂μ)

/-- The pairing is bilinear, with no complex conjugation. -/
def regular (hf : LocallyIntegrable f μ) : Dist E :=
  ⟨{ toFun := fun φ => ∫ x, φ.val x * f x ∂μ
     map_add' := fun φ ψ => by
       change (∫ x, (φ.val x + ψ.val x) * f x ∂μ) = _
       simp_rw [add_mul]
       exact integral_add (test_integrable hf φ) (test_integrable hf ψ)
     map_smul' := fun c φ => by
       change (∫ x, c * φ.val x * f x ∂μ) = _
       simp_rw [mul_assoc]
       exact integral_const_mul c _ }, fun _ h => null_integral hf h⟩

theorem regular_pair (hf : LocallyIntegrable f μ) (φ : Test E) :
    pair (regular hf) φ = ∫ x, φ.val x * f x ∂μ := rfl

theorem regular_eq_iff (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) :
    regular hf = regular hg ↔ f =ᵐ[μ] g := by
  constructor
  · intro e
    apply ae_eq_of_integral_contDiff_smul_eq hf hg
    intro u hu hs
    have h := congrArg (fun T => pair T (complexTest hu hs)) e
    simpa only [regular_pair, complexTest, Complex.real_smul] using h
  · intro e
    apply pair_ext
    intro φ
    exact integral_congr_ae (e.mono fun x hx => congrArg (φ.val x * ·) hx)

variable {u a : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem complex_local (hu : LocallyIntegrable u μ) :
    LocallyIntegrable (fun x => (u x : ℂ)) μ := by
  intro x
  obtain ⟨s,hs,h⟩ := hu x
  exact ⟨s,hs,Integrable.ofReal h⟩

theorem real_pair (hu : LocallyIntegrable u μ) (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) :
    pair (regular (complex_local hu)) (complexTest ha hs) =
      Complex.ofReal (∫ x, a x * u x ∂μ) := by
  rw [regular_pair, ← integral_complex_ofReal]
  simp only [complexTest, Complex.ofReal_mul]

theorem real_weak_pair (hu : LocallyIntegrable u μ) (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) (v : E) :
    pair (weak v (regular (complex_local hu))) (complexTest ha hs) =
      -Complex.ofReal (∫ x, fderiv ℝ a x v * u x ∂μ) := by
  rw [weak_pair, regular_pair, ← integral_complex_ofReal]
  simp only [D_complexTest, Complex.ofReal_mul]


/-- A real C¹ weak identity suffices for equality on all complex tests. -/
theorem weak_of_real {w : E → ℝ} (hu : LocallyIntegrable u μ)
    (hw : LocallyIntegrable w μ) (v : E)
    (h : ∀ a : E → ℝ, ContDiff ℝ 1 a → HasCompactSupport a →
      (∫ x, a x * w x ∂μ) = -(∫ x, fderiv ℝ a x v * u x ∂μ)) :
    weak v (regular (complex_local hu)) = regular (complex_local hw) := by
  apply real_ext
  intro a ha hs
  rw [real_weak_pair hu ha hs, real_pair hw ha hs, h a (ha.of_le (by simp)) hs, Complex.ofReal_neg]

omit [MeasurableSpace E] [BorelSpace E] in
theorem weyl_basis {ι : Type} [DecidableEq ι] (e : Module.Basis ι ℝ E)
    (i j : ι) (T : Dist E) :
    weak (e i) (coord (e.coord j).toContinuousLinearMap T) -
      coord (e.coord j).toContinuousLinearMap (weak (e i) T) =
      if i = j then T else 0 := by
  rw [weyl]
  change (↑(e.repr (e i) j) : ℂ) • T = _
  rw [e.repr_self_apply]
  split <;> simp

end HGM.T5
