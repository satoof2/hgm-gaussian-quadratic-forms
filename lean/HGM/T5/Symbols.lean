module

public import HGM.T5.Annihilators

@[expose] public section

/-! Order symbols and the dimension argument in proof 5a. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace HGM.T5.Symbols
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {n d : ℕ}
abbrev W (n : ℕ) := Fin n → ℂ
abbrev Base (n : ℕ) := (ℂ × ℂ) × W n
abbrev Phase (n : ℕ) := Base n × Base n

/-- A complex d-dimensional patch, with a local differentiable left inverse.
Dimension is measured by the largest dimension of such a patch. -/
def Patch (S : Set (Phase n)) (d : ℕ) : Prop :=
  ∃ (U : Set (W d)) (f : W d → Phase n) (g : Phase n → W d),
    IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, f x ∈ S ∧ g (f x) = x ∧
      DifferentiableAt ℂ f x ∧ DifferentiableAt ℂ g (f x)

def Dimension (S : Set (Phase n)) (d : ℕ) := Patch S d ∧ ∀ k, Patch S k → k ≤ d

theorem Patch.mono {S T : Set (Phase n)} (h : Patch S d) (hst : S ⊆ T) : Patch T d := by
  obtain ⟨U,f,g,ho,hn,h⟩ := h
  exact ⟨U,f,g,ho,hn,fun x hx => ⟨hst (h x hx).1,(h x hx).2⟩⟩

theorem Patch.union {S T : Set (Phase n)} (h : Patch (S ∪ T) d) (hs : IsClosed S) :
    Patch S d ∨ Patch T d := by
  obtain ⟨U,f,g,ho,hn,h⟩ := h
  by_cases e : MapsTo f U S
  · exact .inl ⟨U,f,g,ho,hn,fun x hx => ⟨e hx,(h x hx).2⟩⟩
  unfold MapsTo at e
  push Not at e
  obtain ⟨x,hx,he⟩ := e
  have hn' : U ∩ f ⁻¹' Sᶜ ∈ 𝓝 x :=
    inter_mem (ho.mem_nhds hx) ((h x hx).2.2.1.continuousAt (hs.isOpen_compl.mem_nhds he))
  refine .inr ⟨interior (U ∩ f ⁻¹' Sᶜ),f,g,isOpen_interior,
    ⟨x, mem_interior_iff_mem_nhds.mpr hn'⟩,fun y hy => ?_⟩
  have a := interior_subset hy
  exact ⟨(h y a.1).1.resolve_left a.2,(h y a.1).2⟩

theorem Patch.transfer {S T : Set (Phase n)} (h : Patch S d)
    (a b : Phase n → Phase n) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hi : Function.LeftInverse b a) (hm : MapsTo a S T) : Patch T d := by
  obtain ⟨U,f,g,ho,hn,h⟩ := h
  refine ⟨U,a ∘ f,g ∘ b,ho,hn,fun x hx => ?_⟩
  obtain ⟨hs,he,hf,hg⟩ := h x hx
  exact ⟨hm hs,by simp [hi _,he],(ha _).comp _ hf,
    (show DifferentiableAt ℂ g (b (a (f x))) by rw [hi]; exact hg).comp _ (hb _)⟩

theorem base_rank : Module.finrank ℂ (Base n) = n+2 := by
  simp [Base, W, Module.finrank_prod]; omega

def flat (n : ℕ) : Set (Phase n) := {z | z.2 = 0}

theorem flat_dimension (n : ℕ) : Dimension (flat n) (n+2) := by
  constructor
  · let e := (Module.finBasis ℂ (Base n)).equivFun.toContinuousLinearEquiv
    have H : Patch (flat n) (Module.finrank ℂ (Base n)) := by
      refine ⟨univ,fun x => (e.symm x,0),fun z => e z.1,isOpen_univ,univ_nonempty,fun x _ =>
        ⟨rfl,e.apply_symm_apply _,?_,?_⟩⟩
      · exact (e.symm.differentiableAt).prodMk (differentiableAt_const _)
      · exact e.differentiableAt.comp _ differentiableAt_fst
    rwa [base_rank] at H
  rintro k ⟨U,f,g,ho,⟨x,hx⟩,h⟩
  let F := fun y => (f y).1
  let G := fun z : Base n => g (z,0)
  have eq (y) (hy : y ∈ U) : (F y, (0 : Base n)) = f y :=
    Prod.ext rfl (show (f y).2 = 0 from (h y hy).1).symm
  have hd : DifferentiableAt ℂ G (F x) :=
    (show DifferentiableAt ℂ g (F x,0) by rw [eq x hx]; exact (h x hx).2.2.2).comp (F x)
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have he : G ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (congrArg g (eq y hy)).trans (h y hy).2.1
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hd (show DifferentiableAt ℂ F x from (h x hx).2.2.1.fst), fderiv_id] at hh
  have hi := LinearMap.injective_of_comp_eq_id (fderiv ℂ F x).toLinearMap
    (fderiv ℂ G (F x)).toLinearMap (congrArg ContinuousLinearMap.toLinearMap hh)
  simpa [W, Module.finrank_pi, Nat.add_comm] using LinearMap.finrank_le_finrank_of_injective hi

def pick (a : Bool) (x y : ℂ) := if a then y else x
def flip (a b : Bool) (z : Phase n) : Phase n :=
  (((pick a z.1.1.1 z.2.1.1,pick b z.1.1.2 z.2.1.2),z.1.2),
   ((pick a z.2.1.1 z.1.1.1,pick b z.2.1.2 z.1.1.2),z.2.2))

theorem flip_diff (a b : Bool) : Differentiable ℂ (flip (n := n) a b) := by
  cases a <;> cases b <;> unfold flip pick <;> simp <;> fun_prop

theorem flip_inv (a b : Bool) : Function.LeftInverse (flip (n := n) a b) (flip a b) := by
  intro z
  cases a <;> cases b <;> simp [flip,pick]

def branch (n : ℕ) (a b : Bool) := flip a b ⁻¹' flat n

theorem branch_dimension (n : ℕ) (a b : Bool) : Dimension (branch n a b) (n+2) := by
  have ht : MapsTo (flip a b) (flat n) (branch n a b) := by
    intro x hx
    change flip a b (flip a b x) ∈ flat n
    rwa [flip_inv a b x]
  exact ⟨(flat_dimension n).1.transfer _ _ (flip_diff a b) (flip_diff a b) (flip_inv a b) ht,
    fun k hk => (flat_dimension n).2 k (hk.transfer _ _ (flip_diff a b) (flip_diff a b)
      (flip_inv a b) (fun _ hx => hx))⟩

def locus (n : ℕ) : Set (Phase n) :=
  {z | z.1.1.1 * z.2.1.1 = 0 ∧ z.1.1.2 * z.2.1.2 = 0 ∧ z.2.2 = 0}

theorem four (n : ℕ) : locus n =
    branch n false false ∪ (branch n false true ∪ (branch n true false ∪ branch n true true)) := by
  ext z
  simp only [branch,flat,flip,pick,locus,mul_eq_zero,Prod.mk_eq_zero,mem_ofPred_eq,
    mem_union,mem_preimage,Bool.false_eq_true,↓reduceIte]
  tauto

theorem locus_dimension (n : ℕ) : Dimension (locus n) (n+2) := by
  rw [four]
  have hc (a b) : IsClosed (branch n a b) :=
    (isClosed_eq continuous_snd continuous_const).preimage (flip_diff a b).continuous
  refine ⟨(branch_dimension n false false).1.mono subset_union_left,fun k h => ?_⟩
  rcases h.union (hc _ _) with h|h
  · exact (branch_dimension _ _ _).2 _ h
  rcases h.union (hc _ _) with h|h
  · exact (branch_dimension _ _ _).2 _ h
  rcases h.union (hc _ _) with h|h <;> exact (branch_dimension _ _ _).2 _ h


open GA
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Form (n : ℕ) := E n →L[ℝ] E n
def e (i : Fin n) : E n := EuclideanSpace.single i 1

def coeff (B : Form n) (i j : Fin n) : ℂ := ↑⟪e i,B (e j)⟫
def grad (B : Form n) (w : W n) (i : Fin n) : ℂ :=
  2 * ∑ j, coeff B i j * w j
def quad (B : Form n) (w : W n) : ℂ :=
  ∑ i, ∑ j, coeff B i j * (w i * w j)


def realPoint (w : E n) : W n := fun i => w i

theorem expand (w : E n) : ∑ i, w i • e i = w := by
  simpa [e, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w

theorem real_grad (R : Form n) (w : E n) (i : Fin n) :
    grad R (realPoint w) i = ↑(gradForm R (e i) w) := by
  simp only [gradForm, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [show R w = R (∑ j, w j • e j) by rw [expand]]
  simp only [grad, coeff, realPoint, map_sum, map_smul, inner_sum, real_inner_smul_right,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat, mul_comm]

theorem real_quad (R : Form n) (w : E n) :
    quad R (realPoint w) = ↑⟪w,R w⟫ := by
  have he : ⟪w,R w⟫ = ⟪∑ i, w i • e i,R (∑ j, w j • e j)⟫ := by rw [expand]
  rw [he]
  simp only [quad, coeff, realPoint, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    Complex.ofReal_sum, Complex.ofReal_mul,
    real_inner_smul_right, mul_assoc, mul_comm]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem partial_quad (B : Form n) (h : B.toLinearMap.IsSymmetric)
    (w : W n) (i : Fin n) :
    HasDerivAt (fun t : ℂ => quad B (w + t • (Pi.single i 1 : W n))) (grad B w i) 0 := by
  let a : W n := Pi.single i 1
  have hd (j : Fin n) : HasDerivAt (fun t : ℂ => w j + t * a j) (a j) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const (a j)).const_add (w j))
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hd j).mul (hd k)).const_mul (coeff B j k)
  have hs (j) : coeff B j i = coeff B i j := by
    unfold coeff
    rw [show ⟪e j,B (e i)⟫ = ⟪e i,B (e j)⟫ from
      (h (e j) (e i)).symm.trans (real_inner_comm _ _)]
  convert! hh using 1
  simp only [zero_mul,add_zero,mul_add,Finset.sum_add_distrib]
  simp [a, Pi.single_apply, mul_ite, ite_mul, grad, hs, two_mul]

variable (B C : Form n)
def shear (B C : Form n) (w : W n) (p : ℂ × ℂ) : W n :=
  fun i => grad B w i * p.1 + grad C w i * p.2

def cot (z : Phase n) : Phase n :=
  ((z.1.1 - (quad B z.1.2,quad C z.1.2), z.1.2),
    (z.2.1,z.2.2 + shear B C z.1.2 z.2.1))

def back (z : Phase n) : Phase n :=
  ((z.1.1 + (quad B z.1.2,quad C z.1.2), z.1.2),
    (z.2.1,z.2.2 - shear B C z.1.2 z.2.1))

theorem cot_back : Function.LeftInverse (cot B C) (back B C) := by
  intro z; simp [cot,back]
theorem back_cot : Function.LeftInverse (back B C) (cot B C) := by
  intro z; simp [cot,back]

theorem cot_diff : Differentiable ℂ (cot B C) := by
  unfold cot shear grad quad
  fun_prop
theorem back_diff : Differentiable ℂ (back B C) := by
  unfold back shear grad quad
  fun_prop

def common := cot B C ⁻¹' locus n

theorem common_dimension : Dimension (common B C) (n+2) := by
  refine ⟨(locus_dimension n).1.transfer _ _ (back_diff B C) (cot_diff B C) (cot_back B C) ?_,
    fun k hk => (locus_dimension n).2 k (hk.transfer _ _ (cot_diff B C) (back_diff B C)
      (back_cot B C) (fun _ hx => hx))⟩
  intro z hz
  change cot B C (back B C z) ∈ locus n
  rwa [cot_back B C z]


abbrev V (n : ℕ) := T5.Dist (A (E n))
abbrev Op (n : ℕ) := Module.End ℂ (V n)
abbrev Sym (n : ℕ) := Phase n → ℂ
abbrev sx := mult (slack_smooth (forms_smooth B C) (ContinuousLinearMap.fst ℝ ℝ ℝ))
abbrev sy := mult (slack_smooth (forms_smooth B C) (ContinuousLinearMap.snd ℝ ℝ ℝ))
abbrev dx (n : ℕ) : Op n := weak (Weights.ex,0)
abbrev dy (n : ℕ) : Op n := weak (Weights.ey,0)
abbrev dw (i : Fin n) : Op n := weak (0,e i)
abbrev wop (i : Fin n) : Op n := coord (score (e i))
abbrev slope (R : Form n) (i : Fin n) : Op n := coord (lift (gradForm R (e i)))

/-- A filtered expression and its homogeneous symbol in the indicated degree.
Constants and polynomial multipliers have order zero. Promotion to the next
degree kills the symbol, including the Gaussian multiplication term. -/
inductive Order : ℕ → Op n → Sym n → Prop
  | scalar (c : ℂ) : Order 0 (algebraMap ℂ (Op n) c) (fun _ => c)
  | x : Order 0 (sx B C) (fun z => z.1.1.1 - quad B z.1.2)
  | y : Order 0 (sy B C) (fun z => z.1.1.2 - quad C z.1.2)
  | w (i : Fin n) : Order 0 (wop i) (fun z => z.1.2 i)
  | grad (R : Form n) (i : Fin n) : Order 0 (slope R i) (fun z => Symbols.grad R z.1.2 i)
  | x' : Order 1 (dx n) (fun z => z.2.1.1)
  | y' : Order 1 (dy n) (fun z => z.2.1.2)
  | w' (i : Fin n) : Order 1 (dw i) (fun z => z.2.2 i)
  | up {k P p} : Order k P p → Order (k+1) P 0
  | add {k P Q p q} : Order k P p → Order k Q q → Order k (P+Q) (p+q)
  | mul {k l P Q p q} : Order k P p → Order l Q q → Order (k+l) (P*Q) (p*q)

def filtered (k : ℕ) (P : Op n) := ∃ p, Order B C k P p

theorem filtration_mono {k l : ℕ} (h : k ≤ l) {P : Op n}
    (hp : filtered B C k P) : filtered B C l P := by
  induction h with
  | refl => exact hp
  | step _ ih => obtain ⟨p,hp⟩ := ih; exact ⟨_,hp.up⟩

theorem filtration_mul {k l : ℕ} {P Q : Op n}
    (hp : filtered B C k P) (hq : filtered B C l Q) : filtered B C (k+l) (P*Q) := by
  obtain ⟨_,hp⟩ := hp
  obtain ⟨_,hq⟩ := hq
  exact ⟨_,hp.mul hq⟩

/-- The vector space of operators of order at most k. -/
def step (k : ℕ) : Submodule ℂ (Op n) where
  carrier := {P | filtered B C k P}
  zero_mem' := by
    have h0 : filtered B C 0 (algebraMap ℂ (Op n) 0) := ⟨_,Order.scalar 0⟩
    rw [map_zero] at h0
    exact filtration_mono B C (Nat.zero_le k) h0
  add_mem' := by
    rintro P Q ⟨_,hp⟩ ⟨_,hq⟩
    exact ⟨_,hp.add hq⟩
  smul_mem' := by
    intro c P hp
    have h0 : filtered B C 0 (algebraMap ℂ (Op n) c) := ⟨_,Order.scalar c⟩
    have hh := filtration_mul B C h0 (show filtered B C k P from hp)
    rw [zero_add,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at hh
    exact hh

def Weyl : Subalgebra ℂ (Op n) where
  carrier := {P | ∃ k, filtered B C k P}
  algebraMap_mem' c := ⟨_,_,Order.scalar c⟩
  zero_mem' := by simpa using (show ∃ k, filtered B C k (algebraMap ℂ (Op n) 0) from
    ⟨_,_,Order.scalar 0⟩)
  one_mem' := by simpa using (show ∃ k, filtered B C k (algebraMap ℂ (Op n) 1) from
    ⟨_,_,Order.scalar 1⟩)
  add_mem' := by
    rintro P Q ⟨k,hp⟩ ⟨l,hq⟩
    obtain ⟨_,a⟩ := filtration_mono B C (le_max_left k l) hp
    obtain ⟨_,b⟩ := filtration_mono B C (le_max_right k l) hq
    exact ⟨_,_,a.add b⟩
  mul_mem' := by
    rintro P Q ⟨k,hp⟩ ⟨l,hq⟩
    exact ⟨_,filtration_mul B C hp hq⟩


def X : Weyl B C := ⟨sx B C * dx n, 1, _, (Order.x).mul (.x')⟩
def Y : Weyl B C := ⟨sy B C * dy n, 1, _, (Order.y).mul (.y')⟩
def Z (i : Fin n) : Weyl B C :=
  ⟨dw i + slope B i * dx n + slope C i * dy n + wop i, 1, _,
    (((Order.w' i).add ((Order.grad B i).mul .x')).add
      ((Order.grad C i).mul .y')).add (Order.w i).up⟩

def gens : Set (Weyl B C) := {P | P = X B C ∨ P = Y B C ∨ ∃ i, P = Z B C i}
def I := Ideal.span (gens B C)

/-- Vanishing of every graded expression representing a member of the left ideal.
Quantifying over expressions avoids choosing normal forms. -/
def characteristic (J : Ideal (Weyl B C)) : Set (Phase n) :=
  {z | ∀ P ∈ J, ∀ k p, Order B C k P.val p → p z = 0}

theorem inclusion : characteristic B C (I B C) ⊆ common B C := by
  intro z hz
  have H (P : Weyl B C) (hp : P ∈ gens B C) := hz P (Ideal.subset_span hp)
  have hx := H (X B C) (Or.inl rfl) 1 _ ((Order.x).mul .x')
  have hy := H (Y B C) (Or.inr (Or.inl rfl)) 1 _ ((Order.y).mul .y')
  refine ⟨hx,hy,?_⟩
  funext i
  have hw := H (Z B C i) (Or.inr (Or.inr ⟨i,rfl⟩)) 1 _
    ((((Order.w' i).add ((Order.grad B i).mul .x')).add
      ((Order.grad C i).mul .y')).add (Order.w i).up)
  simpa [cot,shear,add_assoc] using hw

theorem char_upper (k) (h : Patch (characteristic B C (I B C)) k) : k ≤ n+2 :=
  (common_dimension B C).2 k (h.mono (inclusion B C))

def model : V n := u (forms_smooth B C)

theorem model_ne : model B C ≠ 0 := by
  let q := forms B C
  let S : Set (A (E n)) := {z | (q z.2).1 < z.1.1} ∩ {z | (q z.2).2 < z.1.2}
  have hc : Continuous q := (forms_smooth B C).continuous
  have ho : IsOpen S :=
    (isOpen_lt (hc.comp continuous_snd).fst continuous_fst.fst).inter
      (isOpen_lt (hc.comp continuous_snd).snd continuous_fst.snd)
  have hn : S.Nonempty := ⟨(((q 0).1 + 1,(q 0).2 + 1),0),by simp [S]⟩
  have hpos := ho.measure_pos volume hn
  intro hz
  have h0 : LocallyIntegrable (fun _ : A (E n) => (0:ℂ)) volume :=
    continuous_const.locallyIntegrable
  have hr : regular h0 = 0 := by
    apply pair_ext
    intro φ
    rw [regular_pair]
    simp [pair]
  have ha := (regular_eq_iff (local_u (forms_smooth B C)) h0).mp (hz.trans hr.symm)
  apply hpos.ne'
  apply measure_mono_null _ (ae_iff.mp ha)
  intro z hz'
  have hle : q z.2 ≤ z.1 := ⟨le_of_lt hz'.1,le_of_lt hz'.2⟩
  change density q z ≠ 0
  rw [density,indicator_of_mem (show z ∈ {z : A (E n) | q z.2 ≤ z.1} from hle)]
  unfold rho
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)

def ann : Ideal (Weyl B C) where
  carrier := {P | P.val (model B C) = 0}
  zero_mem' := rfl
  add_mem' := by
    intro P Q hp hq
    exact (congrArg₂ (· + ·) (show P.val (model B C) = 0 from hp)
      (show Q.val (model B C) = 0 from hq)).trans (zero_add _)
  smul_mem' := by
    intro P Q hq
    change P.val (Q.val (model B C)) = 0
    rw [show Q.val (model B C) = 0 from hq,map_zero]

theorem annihilates (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) :
    I B C ≤ ann B C := by
  apply Ideal.span_le.mpr
  rintro P (rfl|rfl|⟨i,rfl⟩)
  · exact Lx (forms_smooth B C)
  · exact Ly (forms_smooth B C)
  · exact Lw B C hB hC (e i)

local instance weylRing : Ring (Weyl B C) :=
  @Subalgebra.toRing ℂ (Op n) _ _ _ (Weyl B C)

theorem quotient_nonzero (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) :
    Nontrivial (↥(Weyl B C) ⧸ (I B C : Submodule (Weyl B C) (Weyl B C))) := by
  refine ⟨Submodule.Quotient.mk (1 : Weyl B C),0,fun he => ?_⟩
  have hm : (1 : Weyl B C) ∈ I B C := (Submodule.Quotient.mk_eq_zero (I B C)).mp he
  exact model_ne B C (annihilates B C hB hC hm)

/-- External lower bound, stated for all nonzero cyclic quotients in this
concrete order filtration and the complex patch convention above. -/
def Bernstein : Prop := ∀ J : Ideal (Weyl B C), Nontrivial (↥(Weyl B C) ⧸ (J : Submodule (Weyl B C) (Weyl B C))) →
  Patch (characteristic B C J) (n+2)

theorem holonomic (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric)
    (lower : Bernstein B C) : Dimension (characteristic B C (I B C)) (n+2) :=
  ⟨lower _ (quotient_nonzero B C hB hC),char_upper B C⟩

end HGM.T5.Symbols
