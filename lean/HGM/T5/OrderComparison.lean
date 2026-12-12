module

public import HGM.T5.WeylAction
public import HGM.T5.IntegrationIdeal
public import HGM.T5.IntegrationGrowth
import all HGM.T5.OneVariableImage

@[expose] public section
noncomputable section
namespace HGM.T5.OrderComparison
open Integration GA Symbols WeylAction
open scoped RealInnerProductSpace
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 180000
variable {n : ℕ}

def read : Word → WeylAlgebra ℂ Bool
  | .const c => algebraMap ℂ _ c
  | .x => WeylAlgebra.X ℂ false
  | .y => WeylAlgebra.X ℂ true
  | .dx => WeylAlgebra.D ℂ false
  | .dy => WeylAlgebra.D ℂ true
  | .add a b => read a + read b
  | .mul a b => read a * read b

theorem read_act (w : Word) : act plane (read w) = w.act := by
  induction w with
  | const c => rw [read, AlgHom.commutes, Word.act, Algebra.algebraMap_eq_smul_one]
  | x | y | dx | dy => simp only [read, act_X, act_D]; rfl
  | add _ _ ha hb => rw [read, map_add, ha, hb]; rfl
  | mul _ _ ha hb => rw [read, map_mul, ha, hb]; rfl

theorem read_up (w : Word) (n : ℕ) : act (total n) (up n (read w)) = w.up n := by
  induction w with
  | const c => rw [read, AlgHom.commutes, AlgHom.commutes, Word.up, Algebra.algebraMap_eq_smul_one]
  | x | y | dx | dy => simp only [read, up_X, up_D]; rfl
  | add _ _ ha hb => rw [read, map_add, map_add, ha, hb]; rfl
  | mul _ _ ha hb => rw [read, map_mul, map_mul, ha, hb]; rfl

theorem up_unique {a b : Word} (h : a.act = b.act) (n : ℕ) : a.up n = b.up n := by
  have e : read a = read b := plane_faithful (by rw [read_act, read_act, h])
  rw [← read_up, ← read_up, e]

theorem plane_range : (act plane).range = D2 := by
  ext1 p
  constructor
  · rintro ⟨a, rfl⟩
    induction a using WeylAlgebra.induction_on with
    | halg c => exact ⟨.const c, (read_act (.const c)).symm⟩
    | hX b => cases b
              · exact ⟨.x, (read_act .x).symm⟩
              · exact ⟨.y, (read_act .y).symm⟩
    | hD b => cases b
              · exact ⟨.dx, (read_act .dx).symm⟩
              · exact ⟨.dy, (read_act .dy).symm⟩
    | hadd _ _ h g => rw [map_add]; exact D2.add_mem h g
    | hmul _ _ h g => rw [map_mul]; exact D2.mul_mem h g
  · rintro ⟨w, rfl⟩
    exact ⟨_, read_act w⟩

theorem act_w (i : Fin n) :
    act (total n) (WeylAlgebra.X ℂ (.inr i)) = wop i := by
  rw [act_X]
  unfold wop
  apply congrArg (fun l : Total n →L[ℝ] ℝ => coord l)
  apply ContinuousLinearMap.ext
  intro z
  change z.2 i = ⟪e i, z.2⟫
  simp [e, EuclideanSpace.inner_single_left]

theorem act_dw (i : Fin n) :
    act (total n) (WeylAlgebra.D ℂ (.inr i)) = dw i := act_D _ _

def linCoord : (E n →L[ℝ] ℝ) →ₗ[ℝ] Op n where
  toFun l := coord (GA.lift l)
  map_add' a b := by
    apply LinearMap.ext
    intro T
    apply pair_ext
    intro φ
    change T.val (M _ φ) = T.val (M _ φ) + T.val (M _ φ)
    rw [← map_add]
    congr 1
    apply Subtype.ext
    funext z
    simp [M, GA.lift, add_mul]
  map_smul' c a := by
    apply LinearMap.ext
    intro T
    apply pair_ext
    intro φ
    change T.val (M _ φ) = (c : ℂ) * T.val (M _ φ)
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    apply Subtype.ext
    funext z
    simp [M, GA.lift, mul_assoc]

theorem slope_eq (R : Form n) (i : Fin n) :
    slope R i = ∑ j, (gradForm R (e i) (e j) : ℂ) • wop j := by
  let l := gradForm R (e i)
  have he : l = ∑ j, l (e j) • innerSL ℝ (e j) := by
    ext w
    conv_lhs => rw [← expand w]
    simp [map_sum, e, EuclideanSpace.inner_single_left, mul_comm]
  change linCoord l = _
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

abbrev image (n : ℕ) : Subalgebra ℂ (Op n) := (act (total n)).range

theorem slope_mem (R : Form n) (i : Fin n) : slope R i ∈ image n := by
  rw [slope_eq]
  exact (image n).sum_mem fun j _ => (image n).smul_mem ⟨_, act_w j⟩ _

variable (B C : Form n)
private theorem remove_sum {x y z : Op n} (e : x = y + z)
    (h : x ∈ image n) (g : z ∈ image n) : y ∈ image n := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  refine ⟨a - b, ?_⟩
  have he : act (total n) (a - b) + act (total n) b = y + act (total n) b := by
    rw [← map_add, sub_add_cancel]
    exact e
  apply LinearMap.ext
  intro T
  apply pair_ext
  intro φ
  exact add_right_cancel (show pair (act (total n) (a - b) T) φ + pair (act (total n) b T) φ =
    pair (y T) φ + pair (act (total n) b T) φ from congrArg (fun P : Op n => pair (P T) φ) he)

theorem slack_mem (l : GA.P →L[ℝ] ℝ) (R : Form n)
    (hl : ∀ w, l (forms B C w) = ⟪w,R w⟫)
    (h : coord (l.comp (fstL n)) ∈ image n) :
    mult (slack_smooth (forms_smooth B C) l) ∈ image n := by
  have eq := coord_split (B := B) (C := C) l R hl
  have g : (∑ i, wop i * slope ((1/2:ℝ) • R) i) ∈ image n :=
    (image n).sum_mem fun i _ => (image n).mul_mem ⟨_, act_w i⟩ (slope_mem _ i)
  exact remove_sum eq h g

theorem total_range : image n = Weyl B C := by
  ext1 p
  constructor
  · rintro ⟨a, rfl⟩
    change act (total n) a ∈ Weyl B C
    induction a using WeylAlgebra.induction_on with
    | halg c => rw [AlgHom.commutes]; exact (Weyl B C).algebraMap_mem c
    | hX j =>
      rcases j with (b|i)
      · cases b
        · rw [act_X]; exact up_mem .x
        · rw [act_X]; exact up_mem .y
      · rw [act_w]; exact ⟨_,_,Order.w i⟩
    | hD j =>
      rcases j with (b|i)
      · cases b
        · rw [act_D]; exact up_mem .dx
        · rw [act_D]; exact up_mem .dy
      · rw [act_dw]; exact ⟨_,_,Order.w' i⟩
    | hadd _ _ h g => rw [map_add]; exact (Weyl B C).add_mem h g
    | hmul _ _ h g => rw [map_mul]; exact (Weyl B C).mul_mem h g
  · rintro ⟨k,q,h⟩
    induction h with
    | scalar c => exact (image n).algebraMap_mem c
    | x => exact slack_mem B C _ B (fun _ => rfl) ⟨_, up_X n false⟩
    | y => exact slack_mem B C _ C (fun _ => rfl) ⟨_, up_X n true⟩
    | w i => exact ⟨_, act_w i⟩
    | grad R i => exact slope_mem R i
    | x' => exact ⟨_, up_D n false⟩
    | y' => exact ⟨_, up_D n true⟩
    | w' i => exact ⟨_, act_dw i⟩
    | up _ ih => exact ih
    | add _ _ h g => exact (image n).add_mem h g
    | mul _ _ h g => exact (image n).mul_mem h g

def planeEquiv : WeylAlgebra ℂ Bool ≃ₐ[ℂ] D2 :=
  (AlgEquiv.ofInjective _ plane_faithful).trans (Subalgebra.equivOfEq _ _ plane_range)

def totalEquiv : IntegrationGrowth.A ℂ n ≃ₐ[ℂ] Weyl B C :=
  (AlgEquiv.ofInjective _ (total_faithful n)).trans (Subalgebra.equivOfEq _ _ (total_range B C))

section Transport
variable {R S : Type} [Ring R] [Ring S] (f : R ≃+* S) (I : Ideal S)

def pull : Ideal R := I.comap f.toRingHom

def quotient :
    haveI := RingHomInvPair.of_ringEquiv f
    haveI := RingHomInvPair.symm (↑f : R →+* S) (f.symm : S →+* R)
    (R ⧸ pull f I) ≃ₛₗ[(↑f : R →+* S)] (S ⧸ I) := by
  letI := RingHomInvPair.of_ringEquiv f
  letI := RingHomInvPair.symm (↑f : R →+* S) (f.symm : S →+* R)
  apply Submodule.Quotient.equiv _ _ f.toSemilinearEquiv
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    change f (f.symm y) ∈ I
    rwa [f.apply_symm_apply]
end Transport

theorem read_eq {a : IntegrationGrowth.P ℂ} {w : Word} (h : w.op = planeEquiv a) :
    read w = a := plane_faithful ((read_act w).trans (congrArg Subtype.val h))

theorem up_eq (a : IntegrationGrowth.P ℂ) (w : Word) (h : w.op = planeEquiv a) :
    act (total n) (IntegrationGrowth.up ℂ n a) = w.up n := by
  rw [← read_eq h]
  exact read_up w n

theorem sum_eq (v : Fin n → IntegrationGrowth.A ℂ n) :
    act (total n) (∑ i, IntegrationGrowth.dw ℂ i * v i) =
      ∑ i, dw i * (totalEquiv B C (v i)).val := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  unfold IntegrationGrowth.dw
  rw [act_dw]
  rfl

local instance weylRing : Ring (Weyl B C) :=
  @Subalgebra.toRing ℂ (Op n) _ _ _ (Weyl B C)

theorem member7 (K : Ideal (Weyl B C)) (a : IntegrationGrowth.P ℂ) :
    Member7 K (planeEquiv a) ↔
      a ∈ IntegrationGrowth.J (pull (totalEquiv B C).toRingEquiv K) := by
  rw [IntegrationGrowth.mem_J]
  constructor
  · rintro ⟨w,p,Q,hw,hp,he⟩
    obtain ⟨r,rfl⟩ := (totalEquiv B C).surjective p
    obtain ⟨v,hv⟩ := Function.Surjective.comp_left (totalEquiv B C).surjective Q
    refine ⟨r,hp,v,total_faithful n ?_⟩
    rw [up_eq a w hw, map_add, sum_eq B C, he]
    change _ = _ + ∑ i, dw i * ((totalEquiv B C ∘ v) i).val
    change (totalEquiv B C ∘ v) = Q at hv
    rw [hv]
    rfl
  · rintro ⟨r,hr,v,he⟩
    obtain ⟨w,hw⟩ := (planeEquiv a).property
    have h : w.op = planeEquiv a := Subtype.ext hw
    refine ⟨w,totalEquiv B C r,fun i => totalEquiv B C (v i),h,hr,?_⟩
    rw [← up_eq a w h, he, map_add, sum_eq B C]
    rfl

end HGM.T5.OrderComparison
