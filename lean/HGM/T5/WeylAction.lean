module

public import HGM.T5.Distributions
public import HGM.T5.Probe
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace HGM.T5.WeylAction
open Filter
open scoped Topology

variable {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def origin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Dist E := by
  refine ⟨⟨⟨fun φ => φ.val 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ?_⟩
  intro φ h
  change Tendsto (fun j => (φ j).val 0) atTop (𝓝 0)
  obtain ⟨K, _, hs, hn⟩ := h
  by_cases h0 : (0 : E) ∈ K
  · obtain ⟨c, hc, hb⟩ := hn 0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => hb j 0 h0) hc)
  · have he : ∀ j, (φ j).val 0 = 0 :=
      fun j => by_contra fun hne => h0 (hs j (subset_tsupport _ hne))
    simp_rw [he]
    exact tendsto_const_nhds

theorem dist_nontrivial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Nontrivial (Dist E) := by
  obtain ⟨f, _, hs, hf, _, h0⟩ := exists_contDiff_tsupport_subset (x := (0 : E))
    (n := ⊤) Filter.univ_mem
  refine ⟨origin E, 0, fun h => ?_⟩
  have he := congrArg (fun T => pair T (complexTest hf hs)) h
  change (f 0 : ℂ) = 0 at he
  simp [h0] at he

structure Frame (E σ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  l : σ → E →L[ℝ] ℝ
  v : σ → E
  diag : ∀ i, l i (v i) = 1
  off : ∀ i j, i ≠ j → l j (v i) = 0

variable (F : Frame E σ)

theorem standard : IsWeylPair (fun i => coord (F.l i)) (fun i => weak (F.v i)) := by
  rw [isWeylPair_def]
  refine ⟨fun i j => LinearMap.ext (mult_comm _ _), fun i j => LinearMap.ext (weak_comm _ _),
    ?_, ?_⟩
  · intro i j h
    apply LinearMap.ext
    intro T
    exact sub_eq_zero.mp (by simpa [F.off i j h] using weyl (F.v i) (F.l j) T)
  · intro i
    apply LinearMap.ext
    intro T
    exact sub_eq_iff_eq_add'.mp (by simpa [F.diag] using weyl (F.v i) (F.l i) T)

def act : WeylAlgebra ℂ σ →ₐ[ℂ] Module.End ℂ (Dist E) :=
  WeylAlgebra.lift ℂ ⟨(_, _), standard F⟩

@[simp] theorem act_X (i : σ) : act F (WeylAlgebra.X ℂ i) = coord (F.l i) :=
  WeylAlgebra.lift_X (k := ℂ) ⟨(_, _), standard F⟩ i

@[simp] theorem act_D (i : σ) : act F (WeylAlgebra.D ℂ i) = weak (F.v i) :=
  WeylAlgebra.lift_D (k := ℂ) ⟨(_, _), standard F⟩ i

theorem faithful [FiniteDimensional ℝ E] : Function.Injective (act F) := by
  let := dist_nontrivial E
  exact Probe.lift_inj _ _ (standard F)

abbrev actionModule := Module.compHom (Dist E) (act F).toRingHom

def evalAt (T : Dist E) :
    letI := actionModule F
    WeylAlgebra ℂ σ →ₗ[WeylAlgebra ℂ σ] Dist E := by
  letI := actionModule F
  exact { toFun := fun a => act F a T
          map_add' := fun a b => by rw [map_add]; rfl
          map_smul' := fun a b => by rw [smul_eq_mul, map_mul]; rfl }

def ann (T : Dist E) : Ideal (WeylAlgebra ℂ σ) :=
  letI := actionModule F
  LinearMap.ker (evalAt F T)

theorem mem_ann (T : Dist E) (a : WeylAlgebra ℂ σ) :
    a ∈ ann F T ↔ act F a T = 0 := Iff.rfl

def cyclicIso (T : Dist E) :
    letI := actionModule F
    (WeylAlgebra ℂ σ ⧸ ann F T) ≃ₗ[WeylAlgebra ℂ σ] LinearMap.range (evalAt F T) :=
  letI := actionModule F
  (evalAt F T).quotKerEquivRange

abbrev P := ℝ × ℝ
abbrev W (n : ℕ) := EuclideanSpace ℝ (Fin n)

def plane : Frame P Bool where
  l b := if b then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ
  v b := if b then (0,1) else (1,0)
  diag := by intro i; cases i <;> rfl
  off := by intro i j h; cases i <;> cases j <;> first | rfl | contradiction

def total (n : ℕ) : Frame (P × W n) (Bool ⊕ Fin n) where
  l := Sum.elim (fun b => (plane.l b).comp (ContinuousLinearMap.fst ℝ P (W n)))
    (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ P (W n)))
  v := Sum.elim (fun b => (plane.v b, 0)) (fun i => (0, EuclideanSpace.single i 1))
  diag := by
    rintro (b|i)
    · exact plane.diag b
    · simp
  off := by
    rintro (b|i) (c|j) h
    · exact plane.off b c (fun e => h (congrArg Sum.inl e))
    · simp
    · simp
    · simp [show j ≠ i from fun e => h (congrArg Sum.inr e.symm)]

theorem plane_faithful : Function.Injective (act plane) := faithful plane

theorem total_faithful (n : ℕ) : Function.Injective (act (total n)) := faithful (total n)

open WeylAlgebra in
theorem leftPair (n : ℕ) :
    IsWeylPair (fun b : Bool => X ℂ (Sum.inl b : Bool ⊕ Fin n))
      (fun b => WeylAlgebra.D ℂ (Sum.inl b)) := by
  have h := isWeylPair_X_D ℂ (Bool ⊕ Fin n)
  rw [isWeylPair_def]
  exact ⟨fun _ _ => h.x_mul_x _ _, fun _ _ => h.d_mul_d _ _,
    fun _ _ e => h.d_mul_x_of_ne (fun he => e (Sum.inl.inj he)), fun _ => h.d_mul_x_self _⟩

def up (n : ℕ) : WeylAlgebra ℂ Bool →ₐ[ℂ] WeylAlgebra ℂ (Bool ⊕ Fin n) :=
  WeylAlgebra.lift ℂ ⟨(_, _), leftPair n⟩

theorem up_X (n : ℕ) (b : Bool) :
    act (total n) (up n (WeylAlgebra.X ℂ b)) =
      coord ((plane.l b).comp (ContinuousLinearMap.fst ℝ P (W n))) := by
  rw [up, WeylAlgebra.lift_X]
  exact act_X (total n) (.inl b)

theorem up_D (n : ℕ) (b : Bool) :
    act (total n) (up n (WeylAlgebra.D ℂ b)) = weak (plane.v b, (0 : W n)) := by
  rw [up, WeylAlgebra.lift_D]
  exact act_D (total n) (.inl b)

end HGM.T5.WeylAction
