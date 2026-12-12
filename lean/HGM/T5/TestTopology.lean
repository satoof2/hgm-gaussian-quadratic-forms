module

public import HGM.T5.Distributions
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped Distributions ContDiff Topology

namespace HGM.T5.TestTopology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev LF (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens E), ℂ)

def testsEquiv : Test E ≃ₗ[ℂ] LF E where
  toFun φ := ⟨φ.val, smooth φ, compact φ, Set.subset_univ _⟩
  invFun f := ⟨f, f.contDiff, f.hasCompactSupport⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Vanish (K : Set E) (φ : ℕ → Test E) (i : ℕ) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ (∀ j, 0 ≤ c j) ∧
    ∀ j, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (φ j).val x‖ ≤ c j

variable {K : Set E} {φ : ℕ → Test E}

theorem vanish_deriv {i : ℕ} (h : Vanish K φ (i+1)) (v : E) :
    Vanish K (fun j => D v (φ j)) i := by
  obtain ⟨c,hc,hp,hu⟩ := h
  refine ⟨fun j => ‖v‖ * c j, by simpa using hc.const_mul ‖v‖,
    fun j => mul_nonneg (norm_nonneg _) (hp j),?_⟩
  intro j x hx
  have hd : ContDiff ℝ ∞ (fderiv ℝ (φ j).val) := (smooth _).fderiv_right (by simp)
  exact (norm_iteratedFDeriv_clm_apply_const (c := v) (n := i) (x := x)
    hd.contDiffAt (by simp)).trans (mul_le_mul_of_nonneg_left
      (by rw [norm_iteratedFDeriv_fderiv]; exact hu j x hx) (norm_nonneg _))

variable [FiniteDimensional ℝ E]

theorem vanish_succ {i : ℕ} (h : ∀ v, Vanish K (fun j => D v (φ j)) i) :
    Vanish K φ (i+1) := by
  let b := Module.finBasis ℝ E
  obtain ⟨C,hC,hb⟩ := b.exists_opNorm_le (F := ℂ)
  choose c hc hp hu using fun a => h (b a)
  have ht : Tendsto (fun j => ∑ a, c a j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => hc a)
  have hn (j : ℕ) : 0 ≤ ∑ a, c a j := Finset.sum_nonneg fun a _ => hp a j
  refine ⟨fun j => C * ∑ a, c a j, by simpa using ht.const_mul C,
    fun j => mul_nonneg hC.le (hn j),?_⟩
  intro j x hx
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC.le (hn j))
  intro m
  rw [mul_assoc]
  refine hb (mul_nonneg (hn j) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) ?_
  intro a
  have hd : ContDiff ℝ ∞ (fderiv ℝ (φ j).val) := (smooth _).fderiv_right (by simp)
  rw [← iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  exact (ContinuousMultilinearMap.le_opNorm _ m).trans
    (mul_le_mul_of_nonneg_right ((hu a j x hx).trans
      (Finset.single_le_sum (f := fun a => c a j) (fun a _ => hp a j) (Finset.mem_univ a)))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem small_iff (n : ℕ) : Small K n φ ↔ ∀ i ≤ n, Vanish K φ i := by
  induction n generalizing φ with
  | zero =>
    simp only [Nat.le_zero, forall_eq, Small]
    constructor
    · rintro ⟨c,hc,hu⟩
      refine ⟨fun j => |c j|, by simpa using hc.abs, fun _ => abs_nonneg _, ?_⟩
      intro j x hx
      rw [norm_iteratedFDeriv_zero]
      exact (hu j x hx).trans (le_abs_self _)
    · rintro ⟨c,hc,_,hu⟩
      exact ⟨c,hc,fun j x hx => by simpa only [norm_iteratedFDeriv_zero] using hu j x hx⟩
  | succ n ih =>
    rw [Small]
    constructor
    · rintro ⟨ha,hb⟩ i hi
      rcases i with _ | i
      · exact (ih.mp ha) 0 (Nat.zero_le _)
      exact vanish_succ fun v => ih.mp (hb v) i (by omega)
    · intro h
      exact ⟨ih.mpr fun i hi => h i (by omega),
        fun v => ih.mpr fun i hi => vanish_deriv (h (i+1) (by omega)) v⟩

variable {L : Compacts E}

def forget (u : 𝓓_{L}(E, ℂ)) : Test E := ⟨u,u.contDiff,u.compact_supp⟩

omit [FiniteDimensional ℝ E] in
theorem vanish_iff (u : ℕ → 𝓓_{L}(E, ℂ)) (i : ℕ) :
    Vanish L (fun j => forget (u j)) i ↔
      Tendsto (fun j => ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ L i (u j)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨c,hc,hp,hu⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun j => apply_nonneg _ _) fun j =>
        (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (hp j) i (u j)).mpr (hu j)
  · intro h
    exact ⟨_,h,fun j => apply_nonneg _ _,fun j x _ =>
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ⟩

theorem small_seminorm_iff (u : ℕ → 𝓓_{L}(E, ℂ)) (n : ℕ) :
    Small L n (fun j => forget (u j)) ↔ ∀ i ≤ n,
      Tendsto (fun j => ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ L i (u j)) atTop (𝓝 0) := by
  simp only [small_iff, vanish_iff]

theorem fixed_iff (u : ℕ → 𝓓_{L}(E, ℂ)) :
    (∀ n, Small L n (fun j => forget (u j))) ↔ Tendsto u atTop (𝓝 0) := by
  have ht := ContDiffMapSupportedIn.withSeminorms ℝ E ℂ ⊤ L
  constructor
  · intro h
    rw [ht.tendsto_nhds]
    intro i ε he
    simp only [sub_zero]
    exact ((vanish_iff u i).mp ((small_iff i).mp (h i) i le_rfl)).eventually
      (gt_mem_nhds he)
  · intro h n
    apply (small_iff n).mpr
    intro i _
    apply (vanish_iff u i).mpr
    simpa using! ((ht.continuous_seminorm i).tendsto 0).comp h

theorem null_iff (ψ : ℕ → Test E) :
    Null ψ ↔ ∃ (L : Compacts E) (u : ℕ → 𝓓_{L}(E, ℂ)),
      Tendsto u atTop (𝓝 0) ∧ ∀ j, forget (u j) = ψ j := by
  constructor
  · rintro ⟨K,hK,hs,ht⟩
    let L : Compacts E := ⟨K,hK⟩
    let u : ℕ → 𝓓_{L}(E, ℂ) := fun j => ⟨(ψ j).val,smooth _,fun _ hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hs j h)⟩
    exact ⟨L,u,(fixed_iff u).mp ht,fun _ => rfl⟩
  · rintro ⟨L,u,hu,hψ⟩
    rw [← funext hψ]
    exact ⟨L,L.isCompact,fun j => (u j).tsupport_subset,(fixed_iff u).mpr hu⟩

theorem continuous_iff (T : Test E →ₗ[ℂ] ℂ) :
    Continuous (T.comp testsEquiv.symm.toLinearMap) ↔ T ∈ distributions E := by
  rw [TestFunction.continuous_iff_continuous_comp]
  constructor
  · intro h ψ hψ
    obtain ⟨L,u,hu,he⟩ := (null_iff ψ).mp hψ
    rw [← funext he]
    have ht := ((h L (Set.subset_univ _)).tendsto 0).comp hu
    change Tendsto (fun j => T (forget (u j))) atTop (𝓝 (T 0)) at ht
    rwa [map_zero] at ht
  · intro h L hL
    have := (ContDiffMapSupportedIn.withSeminorms ℝ E ℂ ⊤ L).firstCountableTopology
    rw [continuous_iff_seqContinuous]
    intro u p hu
    have ht := h (fun j => forget (u j - p)) ((null_iff _).mpr
      ⟨L,fun j => u j - p,by simpa using hu.sub (tendsto_const_nhds (x := p)),fun _ => rfl⟩)
    change Tendsto (fun j => T (forget (u j) - forget p)) atTop (𝓝 0) at ht
    simp only [map_sub] at ht
    simpa using! ht.add (tendsto_const_nhds (x := T (forget p)))

/-- The complex continuous dual, with no conjugation in the pairing. -/
def dualEquiv : Dist E ≃ₗ[ℂ] (LF E →L[ℂ] ℂ) where
  toFun T := ⟨T.val.comp testsEquiv.symm.toLinearMap, (continuous_iff _).mpr T.property⟩
  invFun S := ⟨S.toLinearMap.comp testsEquiv.toLinearMap, (continuous_iff _).mp (by
    change Continuous (fun f => S (testsEquiv (testsEquiv.symm f)))
    simpa using S.continuous)⟩
  left_inv T := pair_ext fun φ => congrArg T.val (testsEquiv.symm_apply_apply φ)
  right_inv S := ContinuousLinearMap.ext fun f => congrArg S (testsEquiv.apply_symm_apply f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_pair (T : Dist E) (φ : Test E) :
    dualEquiv T (testsEquiv φ) = pair T φ := rfl

omit [FiniteDimensional ℝ E] in
theorem deriv_test (v : E) (φ : LF E) :
    testsEquiv (D v (testsEquiv.symm φ)) = TestFunction.lineDerivCLM ℂ v φ := by
  ext x
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply]
  simp only [le_top,ite_true]
  rfl

theorem weak_eq (T : Dist E) (v : E) :
    dualEquiv (weak v T) = -((dualEquiv T).comp (TestFunction.lineDerivCLM ℂ v)) := by
  apply ContinuousLinearMap.ext
  intro φ
  change -pair T (D v (testsEquiv.symm φ)) =
    -dualEquiv T (TestFunction.lineDerivCLM ℂ v φ)
  rw [← deriv_test,dual_pair]

def coordTest (l : E →L[ℝ] ℝ) (φ : LF E) : LF E :=
  testsEquiv (M (Complex.ofRealCLM.comp l).contDiff (testsEquiv.symm φ))

omit [FiniteDimensional ℝ E] in
theorem coordTest_apply (l : E →L[ℝ] ℝ) (φ : LF E) (x : E) :
    coordTest l φ x = (l x : ℂ) * φ x := rfl

theorem coord_eq (T : Dist E) (l : E →L[ℝ] ℝ) (φ : LF E) :
    dualEquiv (coord l T) φ = dualEquiv T (coordTest l φ) := rfl

theorem regular_eq [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {f : E → ℂ}
    (hf : LocallyIntegrable f μ) (φ : LF E) :
    dualEquiv (regular hf) φ = ∫ x, φ x * f x ∂μ := rfl

end HGM.T5.TestTopology
