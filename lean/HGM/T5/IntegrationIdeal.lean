module

public import HGM.T5.Symbols
public import HGM.T5.Pushforward

@[expose] public section

/-! Equation (7). Products of operators are compositions (right factor first).
The analytic inclusion is proved using neighborhoods of the closed carrier.
Oaku's algebraic theorem and cyclic submodule closure are explicit parameters. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace HGM.T5.Integration
open Symbols GA Push
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {n : ℕ}
abbrev PlaneOp := Module.End ℂ (T5.Dist P)
abbrev Total (n : ℕ) := A (E n)

inductive Word
  | const (c : ℂ)
  | x | y | dx | dy
  | add (a b : Word)
  | mul (a b : Word)

def Word.act : Word → PlaneOp
  | .const c => c • 1
  | .x => Weights.Xop
  | .y => Weights.Yop
  | .dx => weak Weights.ex
  | .dy => weak Weights.ey
  | .add a b => a.act + b.act
  | .mul a b => a.act * b.act

abbrev fstL (n : ℕ) := ContinuousLinearMap.fst ℝ P (E n)
def Word.up (n : ℕ) : Word → Op n
  | .const c => c • 1
  | .x => coord ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fstL n))
  | .y => coord ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fstL n))
  | .dx => Symbols.dx n
  | .dy => Symbols.dy n
  | .add a b => a.up n + b.up n
  | .mul a b => a.up n * b.up n

def D2 : Subalgebra ℂ PlaneOp where
  carrier := range Word.act
  zero_mem' := ⟨.const 0,by simp [Word.act]⟩
  one_mem' := ⟨.const 1,by simp [Word.act]⟩
  algebraMap_mem' c := ⟨.const c,by rw [Word.act,Algebra.algebraMap_eq_smul_one]⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.add a b,rfl⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.mul a b,rfl⟩

def Word.op (a : Word) : D2 := ⟨a.act,a,rfl⟩

/-- Order filtration on the two remaining variables, using the phase space
of Symbols with no integration variables. -/
inductive Grade : ℕ → Word → Sym 0 → Prop
  | const (c) : Grade 0 (.const c) (fun _ => c)
  | x : Grade 0 .x (fun z => z.1.1.1)
  | y : Grade 0 .y (fun z => z.1.1.2)
  | dx : Grade 1 .dx (fun z => z.2.1.1)
  | dy : Grade 1 .dy (fun z => z.2.1.2)
  | promote {k a p} : Grade k a p → Grade (k+1) a 0
  | add {k a b p q} : Grade k a p → Grade k b q → Grade k (.add a b) (p+q)
  | mul {k l a b p q} : Grade k a p → Grade l b q → Grade (k+l) (.mul a b) (p*q)

def char2 (J : Ideal D2) : Set (Phase 0) :=
  {z | ∀ a : Word, a.op ∈ J → ∀ k p, Grade k a p → p z = 0}

/-- Upper bounds include the zero module. -/
def Hol2 (J : Ideal D2) := ∀ k, Patch (char2 J) k → k ≤ 2
def Hol {B C : Form n} (K : Ideal (Weyl B C)) :=
  ∀ k, Patch (characteristic B C K) k → k ≤ n+2

local instance dRing : Ring D2 := @Subalgebra.toRing ℂ PlaneOp _ _ _ D2

def evalAt (F : T5.Dist P) : D2 →ₗ[D2] T5.Dist P where
  toFun a := a.val F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Ann2 (F : T5.Dist P) : Ideal D2 := LinearMap.ker (evalAt F)
def HolDist (F : T5.Dist P) := Hol2 (Ann2 F)

def cyclicIso (F : T5.Dist P) :
    (D2 ⧸ Ann2 F) ≃ₗ[D2] LinearMap.range (evalAt F) :=
  (evalAt F).quotKerEquivRange

theorem quotient_closed {J K : Ideal D2} (hj : Hol2 J) (hle : J ≤ K) : Hol2 K :=
  fun k hk => hj k (hk.mono fun _ hz a ha => hz a (hle ha))

def Match (S : Set (Total n)) (T : V n) (F : T5.Dist P) :=
  ∀ (φ : Test P) (ψ : Test (Total n)), Lift S φ ψ → pair T ψ = pair F φ

variable {S : Set (Total n)} {T : V n} {F : T5.Dist P}

theorem lift_deriv {φ : Test P} {ψ : Test (Total n)} (h : Lift S φ ψ) (v : Total n) :
    Lift S (D v.1 φ) (D v ψ) := by
  intro z hz
  filter_upwards [(h z hz).fderiv (𝕜 := ℝ)] with p hp
  change fderiv ℝ ψ.val p v = fderiv ℝ φ.val p.1 v.1
  rw [hp]
  change fderiv ℝ (φ.val ∘ (fstL n)) p v = _
  rw [fderiv_comp _ ((smooth φ).differentiable (by simp) _) (fstL n).differentiableAt,
    (fstL n).hasFDerivAt.fderiv]
  rfl

theorem match_d (h : Match S T F) (v : P) : Match S (weak (v,0) T) (weak v F) := by
  intro φ ψ he
  rw [weak_pair,weak_pair,h _ _ (lift_deriv he (v,0))]

theorem match_coord (h : Match S T F) (l : P →L[ℝ] ℝ) :
    Match S (coord (l.comp (fstL n)) T) (coord l F) := by
  intro φ ψ he
  rw [coord_pair,coord_pair]
  apply h
  intro z hz
  filter_upwards [he z hz] with p hp
  exact congrArg (fun c => (l p.1 : ℂ) * c) hp

theorem match_word (a : Word) (h : Match S T F) :
    Match S (a.up n T) (a.act F) := by
  induction a generalizing T F with
  | const c =>
    intro φ ψ he
    exact congrArg (c * ·) (h φ ψ he)
  | x => exact match_coord h _
  | y => exact match_coord h _
  | dx => exact match_d h _
  | dy => exact match_d h _
  | add a b ha hb =>
    intro φ ψ he
    exact congrArg₂ (· + ·) (ha h φ ψ he) (hb h φ ψ he)
  | mul a b ha hb => exact ha (hb h)

def LocalZero (S : Set (Total n)) (T : V n) :=
  ∀ ψ : Test (Total n), (∀ z ∈ S, ψ.val =ᶠ[𝓝 z] 0) → pair T ψ = 0

theorem LocalZero.der (h : LocalZero S T) (v : Total n) : LocalZero S (weak v T) := by
  intro ψ he
  rw [weak_pair,neg_eq_zero]
  apply h
  intro z hz
  filter_upwards [(he z hz).fderiv (𝕜 := ℝ)] with p hp
  change fderiv ℝ ψ.val p v = 0
  rw [hp]
  simp

theorem LocalZero.times (h : LocalZero S T) {a : Total n → ℂ}
    (ha : ContDiff ℝ ∞ a) : LocalZero S (mult ha T) := by
  intro ψ he
  rw [mult_pair]
  apply h
  intro z hz
  filter_upwards [he z hz] with p hp
  change a p * ψ.val p = 0
  rw [hp]; exact mul_zero _

variable {B C : Form n}

theorem local_op (Q : Weyl B C) (h : LocalZero S T) : LocalZero S (Q.val T) := by
  obtain ⟨Q,k,p,hq⟩ := Q
  change LocalZero S (Q T)
  induction hq generalizing T with
  | scalar c =>
    intro ψ he
    change c * pair T ψ = 0
    rw [h ψ he,mul_zero]
  | x | y | w | grad => exact h.times _
  | x' | y' | w' => exact h.der _
  | up _ ih => exact ih h
  | add _ _ ha hb =>
    intro ψ he
    exact (congrArg₂ (· + ·) (ha h ψ he) (hb h ψ he)).trans (zero_add _)
  | mul _ _ ha hb => exact ha (hb h)


/-- Membership in (K + ∑ ∂ᵢD) ∩ D₂. The Qᵢ act first. -/
def Member7 (K : Ideal (Weyl B C)) (a : D2) :=
  ∃ (w : Word) (p : Weyl B C) (Q : Fin n → Weyl B C),
    w.op = a ∧ p ∈ K ∧ w.up n = p.val + ∑ i, dw i * (Q i).val

def Kills (K : Ideal (Weyl B C)) (T : V n) := ∀ p ∈ K, p.val T = 0

theorem vertical (h : LocalZero S T) (Q : Weyl B C) (i : Fin n)
    {φ : Test P} {ψ : Test (Total n)} (he : Lift S φ ψ) :
    pair ((dw i * Q.val) T) ψ = 0 := by
  change pair (weak (0,e i) (Q.val T)) ψ = 0
  rw [weak_pair,neg_eq_zero]
  apply local_op Q h
  intro z hz
  filter_upwards [lift_deriv he (0,e i) z hz] with p hp
  exact hp.trans (show fderiv ℝ φ.val p.1 0 = 0 from map_zero _)

theorem member_kills {K : Ideal (Weyl B C)} (hk : Kills K T)
    (hp : Projects S T F) {a : D2} (ha : Member7 K a) : a ∈ Ann2 F := by
  obtain ⟨w,p,Q,rfl,hpK,hw⟩ := ha
  have hm : Match S T F := fun φ => (hp.2.2 φ).2
  have hl : LocalZero S T := by
    intro ψ he
    rw [hm 0 ψ he]
    exact map_zero _
  change w.act F = 0
  apply pair_ext
  intro φ
  obtain ⟨ψ,he⟩ := (hp.2.2 φ).1
  rw [← match_word w hm φ ψ he,hw,LinearMap.add_apply,hk p hpK,zero_add]
  let ev : Op n →ₗ[ℂ] ℂ :=
    { toFun := fun A => pair (A T) ψ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (∑ i, dw i * (Q i).val) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => vertical hl (Q i) i he


theorem coord_split (l : P →L[ℝ] ℝ) (R : Form n)
    (hl : ∀ w, l (forms B C w) = ⟪w,R w⟫) :
    coord (l.comp (fstL n)) = mult (slack_smooth (forms_smooth B C) l) +
      ∑ i, wop i * slope ((1/2:ℝ) • R) i := by
  let L := (1/2:ℝ) • R
  have hgrad (i : Fin n) (w : E n) : gradForm L (e i) w = ⟪e i,R w⟫ := by
    simp only [gradForm,L,smul_apply,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,real_inner_smul_right,smul_eq_mul]
    ring
  have hsum (w : E n) : (∑ i, ⟪e i,w⟫ * gradForm L (e i) w) = ⟪w,R w⟫ := by
    conv_rhs => lhs; rw [← expand w]
    simp only [sum_inner,real_inner_smul_left,hgrad]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ⟪e i,w⟫ = w i by simp [e,EuclideanSpace.inner_single_left]]
  have eq : coord (l.comp (fstL n)) = mult (slack_smooth (forms_smooth B C) l) +
      ∑ i, wop i * slope L i := by
    apply LinearMap.ext
    intro U
    apply pair_ext
    intro ψ
    let ev : Op n →ₗ[ℂ] ℂ :=
      { toFun := fun A => pair (A U) ψ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change _ = ev (_ + ∑ i, wop i * slope L i)
    rw [map_add,map_sum]
    let m (a : Total n →L[ℝ] ℝ) := M (Complex.ofRealCLM.comp a).contDiff
    change U.val (m (l.comp (fstL n)) ψ) =
      U.val (M (slack_smooth (forms_smooth B C) l) ψ) +
      ∑ i, U.val (m (lift (gradForm L (e i))) (m (score (e i)) ψ))
    rw [← map_sum,← map_add]
    congr 1
    apply Subtype.ext
    funext p
    have he := congrArg Complex.ofReal (hsum p.2)
    rw [Complex.ofReal_sum] at he
    simp [Complex.ofReal_mul] at he
    simp [m,M,slack,fstL,score,lift,hl,← mul_assoc,← Finset.sum_mul,← add_mul]
    left
    simp_rw [mul_comm (↑(gradForm L _ _) : ℂ)]
    rw [he,sub_add_cancel]
  exact eq

theorem coord_mem (l : P →L[ℝ] ℝ) (R : Form n)
    (hl : ∀ w, l (forms B C w) = ⟪w,R w⟫)
    (hs : mult (slack_smooth (forms_smooth B C) l) ∈ Weyl B C) :
    coord (l.comp (fstL n)) ∈ Weyl B C := by
  let L := (1/2:ℝ) • R
  have eq := coord_split l R hl
  rw [eq]
  apply (Weyl B C).add_mem hs
  apply (Weyl B C).sum_mem
  intro i _
  exact ⟨_,_,(Order.w i).mul (Order.grad L i)⟩

theorem up_mem (a : Word) : a.up n ∈ Weyl B C := by
  induction a with
  | const c => rw [Word.up,← Algebra.algebraMap_eq_smul_one]; exact (Weyl B C).algebraMap_mem c
  | x => exact coord_mem (ContinuousLinearMap.fst ℝ ℝ ℝ) B (fun _ => rfl) ⟨_,_,Order.x⟩
  | y => exact coord_mem (ContinuousLinearMap.snd ℝ ℝ ℝ) C (fun _ => rfl) ⟨_,_,Order.y⟩
  | dx => exact ⟨_,_,Order.x'⟩
  | dy => exact ⟨_,_,Order.y'⟩
  | add _ _ ha hb => exact (Weyl B C).add_mem ha hb
  | mul _ _ ha hb => exact (Weyl B C).mul_mem ha hb

theorem up_comm (a : Word) (i : Fin n) : a.up n * dw i = dw i * a.up n := by
  have hc (l : P →L[ℝ] ℝ) :
      coord (l.comp (fstL n)) * dw i = dw i * coord (l.comp (fstL n)) := by
    apply LinearMap.ext
    intro U
    have he := weyl (0,e i) (l.comp (fstL n)) U
    simp [fstL] at he
    exact (sub_eq_zero.mp he).symm
  induction a with
  | const c => rw [Word.up,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  | x => rw [Word.up]; exact hc (ContinuousLinearMap.fst ℝ ℝ ℝ)
  | y => rw [Word.up]; exact hc (ContinuousLinearMap.snd ℝ ℝ ℝ)
  | dx => rw [Word.up]; exact LinearMap.ext fun U => weak_comm (Weights.ex,0) (0,e i) U
  | dy => rw [Word.up]; exact LinearMap.ext fun U => weak_comm (Weights.ey,0) (0,e i) U
  | add _ _ ha hb => rw [Word.up,add_mul,mul_add,ha,hb]
  | mul _ _ ha hb => rw [Word.up,mul_assoc,hb,← mul_assoc,ha,mul_assoc]

def J (K : Ideal (Weyl B C)) : Ideal D2 where
  carrier := {a | Member7 K a}
  zero_mem' := by
    refine ⟨.const 0,0,fun _ => 0,?_,K.zero_mem,?_⟩
    · apply Subtype.ext; simp [Word.op,Word.act]
    · simp [Word.up]
  add_mem' := by
    rintro _ _ ⟨a,p,Q,rfl,hp,ha⟩ ⟨b,r,R,rfl,hr,hb⟩
    refine ⟨.add a b,p+r,fun i => Q i + R i,rfl,K.add_mem hp hr,?_⟩
    simp only [Word.up,ha,hb,Subalgebra.coe_add,mul_add,Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro ⟨_,a,rfl⟩ _ ⟨b,p,Q,rfl,hp,hb⟩
    let A : Weyl B C := ⟨a.up n,up_mem a⟩
    refine ⟨.mul a b,A*p,fun i => A * Q i,rfl,K.mul_mem_left A hp,?_⟩
    rw [Word.up,hb,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,up_comm a i,mul_assoc]
    rfl

/-- Algebraic direct image theorem. No analytic annihilation is assumed. -/
def Oaku (B C : Form n) := ∀ K : Ideal (Weyl B C), Hol K →
  Hol2 (J K)

theorem integrate {K : Ideal (Weyl B C)} (alg : Oaku B C) (hK : Hol K)
    (hk : Kills K T) (hp : Projects S T F) :
    (∃ J : Ideal D2, (∀ a, a ∈ J ↔ Member7 K a) ∧ Hol2 J ∧ J ≤ Ann2 F) ∧ HolDist F := by
  have hh := alg K hK
  have hle : J K ≤ Ann2 F := fun _ ha => member_kills hk hp ha
  exact ⟨⟨J K,fun _ => Iff.rfl,hh,hle⟩,quotient_closed hh hle⟩

/-- The kernel of a ↦ a r modulo K is the left ideal for the cyclic
submodule generated by the class of r. -/
def colon {R : Type} [Semiring R] (K : Ideal R) (r : R) : Ideal R where
  carrier := {a | a*r ∈ K}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a+b)*r ∈ K
    rw [add_mul]
    exact K.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change (a*b)*r ∈ K
    rw [mul_assoc]
    exact K.mul_mem_left _ hb

/-- A quotient by a smaller left ideal maps onto the original cyclic quotient. -/
theorem quotient_onto {R : Type} [Ring R] {J K : Ideal R} (hle : J ≤ K) :
    ∃ π : (R ⧸ (J : Submodule R R)) →ₗ[R] (R ⧸ (K : Submodule R R)),
      Function.Surjective π ∧ ∀ a : R, π (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := by
  have h : (J : Submodule R R) ≤ Submodule.comap (LinearMap.id : R →ₗ[R] R) K := hle
  refine ⟨Submodule.mapQ _ _ _ h, ?_, fun _ => rfl⟩
  intro y
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (K : Submodule R R) y
  exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- The class of a in D/(K:r) maps to the class of a*r in D/K.
This identifies the cyclic submodule to which the closure hypothesis applies. -/
theorem colon_embedding {R : Type} [Ring R] (K : Ideal R) (r : R) :
    ∃ ι : (R ⧸ (colon K r : Submodule R R)) →ₗ[R] (R ⧸ (K : Submodule R R)),
      Function.Injective ι ∧ ∀ a : R,
        ι (Submodule.Quotient.mk a) = Submodule.Quotient.mk (a * r) := by
  let f : R →ₗ[R] R := {
    toFun := fun a => a * r
    map_add' := fun a b => add_mul a b r
    map_smul' := fun a b => mul_assoc a b r }
  have hf : (colon K r : Submodule R R) ≤ Submodule.comap f K :=
    fun _ ha => ha
  refine ⟨Submodule.mapQ _ _ f hf, ?_, fun _ => rfl⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (colon K r : Submodule R R) x
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((Submodule.Quotient.mk_eq_zero (K : Submodule R R)).mp (show
      (Submodule.Quotient.mk (a*r) : R ⧸ (K : Submodule R R)) = 0 from hx))

/-- Compose quotient_onto with cyclicIso for the map onto D₂F. -/
theorem cyclic_surjection {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {L K : Ideal R} (hle : L ≤ K) (e : (R ⧸ (K : Submodule R R)) ≃ₗ[R] M) :
    ∃ π : (R ⧸ (L : Submodule R R)) →ₗ[R] M,
      Function.Surjective π ∧ ∀ a : R, π (Submodule.Quotient.mk a) = e (Submodule.Quotient.mk a) := by
  obtain ⟨q,hq,ha⟩ := quotient_onto hle
  refine ⟨e.toLinearMap.comp q, e.surjective.comp hq, ?_⟩
  intro a
  rw [LinearMap.comp_apply, ha]
  rfl

def SubClosed (B C : Form n) :=
  ∀ K : Ideal (Weyl B C), Hol K → ∀ r, Hol (colon K r)
def PlaneClosed := ∀ J : Ideal D2, Hol2 J → ∀ r, Hol2 (colon J r)

theorem generated {K : Ideal (Weyl B C)} (hk : Kills K T) (r : Weyl B C) :
    Kills (colon K r) (r.val T) := fun p hp => hk (p*r) hp

theorem derivative (hc : PlaneClosed) (hf : HolDist F) (w : Word) :
    HolDist (w.act F) :=
  quotient_closed (hc _ hf w.op) (fun _ ha => ha)

theorem kills_I (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) :
    Kills (I B C) (model B C) := fun _ hp => annihilates B C hB hC hp

theorem corollary5 (alg : Oaku B C) (hB : B.toLinearMap.IsSymmetric)
    (hC : C.toLinearMap.IsSymmetric) (pos : ∀ w ≠ 0, 0 < ⟪w,B w⟫) :
    HolDist (regular (complex_local (local_cdf (forms_smooth B C).continuous))) :=
  (integrate alg (char_upper B C) (kills_I hB hC) (forms_project B C pos)).2


section Spectral
open HGM.Normal
variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))
abbrev N := Fintype.card (Index s)
def idx := Fintype.equivFin (Index s)
def rotate : E (N s) ≃ₗᵢ[ℝ] Space s := (b.reindex (idx s)).repr.symm
def axis (i : Fin k) (j : Fin (s.mult i)) := e (idx s ⟨i,j⟩)
def diag : Form (N s) :=
  ∑ i, ∑ j : Fin (s.mult i), s.lam i • (innerSL ℝ (axis s i j)).smulRight (axis s i j)
abbrev ident (m : ℕ) : Form m := ContinuousLinearMap.id ℝ _

theorem diag_sym : (diag s).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪diag s v,w⟫ = ⟪v,diag s w⟫
  simp only [diag,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm v (axis s i j)]
  ring

theorem rotate_coord (w : E (N s)) (j : Index s) :
    b.repr (rotate s b w) j = w (idx s j) := by
  have h := (b.reindex (idx s)).repr.apply_symm_apply w
  have he := congrArg (fun x : E (N s) => x (idx s j)) h
  rw [show b.repr (rotate s b w) j = b.repr (rotate s b w) ((idx s).symm ((idx s) j)) by rw [Equiv.symm_apply_apply]]
  simpa only [OrthonormalBasis.repr_reindex,rotate] using he

theorem point_rotate (w : E (N s)) :
    Weights.point s b (rotate s b w) = forms (ident _) (diag s) w := by
  apply Prod.ext
  · change Normal.X s b (rotate s b w) = ⟪w,w⟫
    rw [X_eq,LinearIsometryEquiv.norm_map,real_inner_self_eq_norm_sq]
  change Normal.Y s b (rotate s b w) = ⟪w,diag s w⟫
  rw [real_inner_comm]
  simp only [Normal.Y,R,rotate_coord,diag,sum_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    sum_inner,real_inner_smul_left,axis,e,EuclideanSpace.inner_single_left,map_one,one_mul,
    Finset.mul_sum,sq]

abbrev q := forms (ident (N s)) (diag s)
abbrev smoothQ := forms_smooth (ident (N s)) (diag s)
abbrev carrier := Push.region (q s)
abbrev big := Weyl (ident (N s)) (diag s)
abbrev source := model (ident (N s)) (diag s)

theorem transfer_mass (a : Space s → ℝ) (z : P) :
    mass (q s) (a ∘ rotate s b) z = mass (Weights.point s b) a z := by
  apply Complex.ofReal_injective
  rw [← marginal (smoothQ s).continuous, ← marginal (smooth_point s b).continuous,
    ← (rotate s b).measurePreserving.integral_comp (rotate s b).toHomeomorph.measurableEmbedding
      (fun w => (a w : ℂ) * density (Weights.point s b) (z,w))]
  apply integral_congr_ae
  filter_upwards with w
  simp [density,indicator,point_rotate,rho_pdf,Normal.pdf,
    N,Normal.Space,Normal.Vec]

theorem proper_carrier : Proper (carrier s) := by
  apply region_proper (smoothQ s).continuous
  exact ⟨1,one_pos,fun w => by rw [one_mul]; exact (real_inner_self_eq_norm_sq w).symm.le⟩

theorem projectF : Projects (carrier s) (source s) (Weights.F s b) := by
  refine ⟨proper_carrier s,support_u (smoothQ s),fun φ =>
    ⟨exists_lift (proper_carrier s) φ,fun ψ hψ => ?_⟩⟩
  have h := pairing_weight (smoothQ s) ((fun _ : Space s => (1:ℝ)) ∘ rotate s b)
    φ ψ hψ ψ (fun _ => by simp)
  change pair (u (smoothQ s)) ψ = _
  rw [h, Weights.F, regular_pair]
  apply integral_congr_ae
  filter_upwards with z
  rw [transfer_mass]
  simp [mass,Normal.F,event,Weights.point]
  exact Or.inl rfl

def block (i : Fin k) : big s :=
  ∑ j : Fin (s.mult i), (⟨wop (idx s ⟨i,j⟩),0,_,Order.w _⟩ : big s) ^ 2

def wt (i : Fin k) : Total (N s) → ℂ :=
  fun p => ↑(R s b i (rotate s b p.2))

theorem wt_smooth (i : Fin k) : ContDiff ℝ ∞ (wt s b i) :=
  Complex.ofRealCLM.contDiff.comp ((smooth_R s b i).comp
    ((rotate s b).toContinuousLinearEquiv.contDiff.comp contDiff_snd))

theorem block_action (i : Fin k) (U : V (N s)) :
    (block s i).val U = mult (wt_smooth s b i) U := by
  apply pair_ext
  intro ψ
  let ev : big s →ₗ[ℂ] ℂ :=
    { toFun := fun A => pair (A.val U) ψ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (block s i) = _
  rw [block,map_sum,mult_pair]
  let m (j : Fin (s.mult i)) :=
    M (Complex.ofRealCLM.comp (score (axis s i j))).contDiff
  change (∑ j, U.val (m j (m j ψ))) = U.val _
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  funext p
  simp [m, M, wt, R, rotate_coord, score, lift, axis, e, EuclideanSpace.inner_single_left,
    Finset.sum_mul,sq,mul_assoc]

theorem projectG (i : Fin k) :
    Projects (carrier s) ((block s i).val (source s)) (Weights.G s b i) := by
  rw [block_action s b]
  refine ⟨proper_carrier s,(mult_support _ _).trans (support_u (smoothQ s)),fun φ =>
    ⟨exists_lift (proper_carrier s) φ,fun ψ hψ => ?_⟩⟩
  rw [mult_pair,Weights.G,regular_pair]
  have h := pairing_weight (smoothQ s) (R s b i ∘ rotate s b) φ ψ hψ
    (M (wt_smooth s b i) ψ) (fun _ => rfl)
  refine h.trans (integral_congr_ae ?_)
  filter_upwards with z
  rw [transfer_mass]
  rfl


theorem theorem5_one (alg : Oaku (ident (N s)) (diag s))
    (sub : SubClosed (ident (N s)) (diag s)) (plane : PlaneClosed) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) := by
  have hk := kills_I (B := ident (N s)) (fun _ _ => rfl) (diag_sym s)
  have hh : Hol (I (ident (N s)) (diag s)) := char_upper _ _
  refine ⟨(integrate alg hh hk (projectF s b)).2,fun i => ?_⟩
  have hg := (integrate alg (sub _ hh (block s i)) (generated hk (block s i))
    (projectG s b i)).2
  have hs := derivative plane hg .dy
  exact ⟨hg,derivative plane hg .dx,hs,derivative plane hs .dx⟩

end Spectral
end HGM.T5.Integration
