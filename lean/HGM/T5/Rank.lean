module

public import HGM.T5.Euler
public import HGM.System
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open scoped TensorProduct ContDiff nonZeroDivisors
namespace HGM.T5.Rank
open _root_.HGM.T5.Weights

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
abbrev R := MvPolynomial Bool ℂ
abbrev K := FractionRing R
abbrev V := T5.Dist Plane
abbrev ι := algebraMap R K

-- false denotes x and true denotes y.
def axis : Bool → Plane
  | false => ex
  | true => ey

def var : Bool → Plane → ℂ
  | false => fun z => z.1
  | true => fun z => z.2

def eval : R →ₐ[ℂ] (Plane → ℂ) := MvPolynomial.aeval var

theorem smooth_eval (p : R) : ContDiff ℝ ∞ (eval p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [eval, MvPolynomial.aeval_C]
    exact contDiff_const
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, show eval (MvPolynomial.X i) = var i from MvPolynomial.aeval_X _ _]
    apply hp.mul
    cases i
    · exact (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff
    · exact (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff

def action : R →+* Module.End ℂ V where
  toFun p := mult (smooth_eval p)
  map_one' := by
    apply LinearMap.ext
    intro U
    apply pair_ext
    intro φ
    have e : T5.M (smooth_eval 1) φ = φ := by
      apply Subtype.ext
      funext z
      change eval 1 z * φ.val z = _
      rw [map_one, Pi.one_apply, one_mul]
    exact congrArg U.val e
  map_zero' := by
    apply LinearMap.ext
    intro U
    apply pair_ext
    intro φ
    have e : T5.M (smooth_eval 0) φ = 0 := by
      apply Subtype.ext
      funext z
      change eval 0 z * φ.val z = _
      rw [map_zero, Pi.zero_apply, zero_mul]
      rfl
    exact (congrArg U.val e).trans (map_zero U.val)
  map_add' p q := by
    apply LinearMap.ext
    intro U
    apply pair_ext
    intro φ
    have e : T5.M (smooth_eval (p+q)) φ =
        T5.M (smooth_eval p) φ + T5.M (smooth_eval q) φ := by
      apply Subtype.ext
      funext z
      change eval (p+q) z * φ.val z = eval p z * φ.val z + eval q z * φ.val z
      rw [map_add, Pi.add_apply, add_mul]
    exact (congrArg U.val e).trans (map_add U.val _ _)
  map_mul' p q := by
    apply LinearMap.ext
    intro U
    apply pair_ext
    intro φ
    refine congrArg U.val ?_
    apply Subtype.ext
    funext z
    change eval (p*q) z * φ.val z = eval q z * (eval p z * φ.val z)
    rw [map_mul, Pi.mul_apply, mul_assoc, mul_left_comm]

scoped instance : Module R V := Module.compHom V action

open MvPolynomial

theorem C_act (c : ℂ) (u : V) : (C c : R) • u = c • u := by
  apply pair_ext
  intro φ
  have e : T5.M (smooth_eval (C c)) φ = c • φ := by
    apply Subtype.ext
    funext z
    change eval (C c) z * φ.val z = _
    rw [eval, aeval_C]
    rfl
  exact (congrArg u.val e).trans (map_smul u.val c φ)

theorem X_act (i : Bool) (u : V) : (X i : R) • u = (if i then Yop else Xop) u := by
  apply pair_ext
  intro φ
  cases i <;> refine congrArg u.val ?_ <;> apply Subtype.ext <;> funext z <;>
    change eval (X _) z * φ.val z = _ <;> rw [eval, aeval_X] <;> rfl

def d (i : Bool) := weak (axis i)

theorem leibniz_R (i : Bool) (p : R) (u : V) :
    d i (p • u) = pderiv i p • u + p • d i u := by
  induction p using MvPolynomial.induction_on generalizing u with
  | C c => rw [C_act, map_smul, pderiv_C, zero_smul, zero_add, C_act]
  | add p q hp hq =>
    rw [add_smul, map_add, hp, hq, map_add, add_smul, add_smul]
    abel
  | mul_X p j hp =>
    have hv : d i ((X j : R) • u) = pderiv i (X j : R) • u + (X j : R) • d i u := by
      rw [X_act, X_act, ← sub_eq_iff_eq_add]
      cases i <;> cases j <;> simp [d, axis, ex, ey, Xop, Yop, weyl, pderiv_X]
    rw [mul_smul, hp, hv, smul_add, pderiv_mul, add_smul, mul_smul, mul_smul, mul_smul]
    abel

-- Extending p ↦ p + ε∂p (ε² = 0) gives the quotient rule over K.
def jet (i : Bool) : R →+* TrivSqZeroExt K K where
  toFun p := (ι p, ι (pderiv i p))
  map_zero' := by change (ι 0, ι (pderiv i 0)) = ((0,0) : K × K); simp
  map_one' := by change (ι 1, ι (pderiv i 1)) = ((1,0) : K × K); simp
  map_add' p q := by
    change (ι (p+q), ι (pderiv i (p+q))) = (ι p + ι q, ι (pderiv i p) + ι (pderiv i q))
    simp
  map_mul' p q := by
    change (ι (p*q), ι (pderiv i (p*q))) = (ι p * ι q, ι p * ι (pderiv i q) + ι (pderiv i p) * ι q)
    simp [mul_comm]

theorem jet_unit (i : Bool) (p : R⁰) : IsUnit (jet i p) :=
  by rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; exact IsLocalization.map_units K p

def extend (i : Bool) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (P := TrivSqZeroExt K K) (S := K) (M := R⁰) (g := jet i) (jet_unit i)

private theorem fst_extend (i : Bool) (a : K) : (extend i a).fst = a := by
  have h : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (extend i) = RingHom.id K := by
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro p
    change (extend i (ι p)).fst = ι p
    rw [extend, IsLocalization.lift_eq (P := TrivSqZeroExt K K) (g := jet i) (jet_unit i)]
    rfl
  exact DFunLike.congr_fun h a

def diffK (i : Bool) : K →+ K where
  toFun a := (extend i a).snd
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

theorem diffK_poly (i : Bool) (p : R) : diffK i (ι p) = ι (pderiv i p) := by
  change (extend i (ι p)).snd = _
  rw [extend, IsLocalization.lift_eq (P := TrivSqZeroExt K K) (g := jet i) (jet_unit i)]
  rfl

theorem diffK_mul (i : Bool) (a b : K) :
    diffK i (a*b) = a * diffK i b + diffK i a * b := by
  change (extend i (a*b)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_extend, fst_extend]
  rfl

abbrev L := K ⊗[R] V
def loc : V →ₗ[R] L := TensorProduct.mk R K V 1

theorem loc_smul (p : R) (u : V) : loc (p • u) = ι p • loc u := by
  change (1 : K) ⊗ₜ[R] (p • u) = ι p • ((1 : K) ⊗ₜ[R] u)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  exact congrArg (fun a : K => a ⊗ₜ[R] u) (Algebra.smul_def p (1 : K))

def onTensor (i : Bool) : K →+ V →+ L where
  toFun a :=
    { toFun := fun u => diffK i a ⊗ₜ[R] u + a ⊗ₜ[R] d i u
      map_zero' := by simp
      map_add' := fun u v => by simp only [map_add, TensorProduct.tmul_add]; abel }
  map_zero' := by ext; simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro u
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, TensorProduct.add_tmul,
      AddMonoidHom.add_apply]
    abel

theorem balanced (i : Bool) (p : R) (a : K) (u : V) :
    onTensor i (p • a) u = onTensor i a (p • u) := by
  change diffK i (p • a) ⊗ₜ[R] u + (p • a) ⊗ₜ[R] d i u =
    diffK i a ⊗ₜ[R] (p • u) + a ⊗ₜ[R] d i (p • u)
  rw [leibniz_R, TensorProduct.tmul_add]
  simp only [← TensorProduct.smul_tmul]
  erw [Algebra.smul_def p a, Algebra.smul_def p (diffK i a), Algebra.smul_def (pderiv i p) a]
  simp only [diffK_mul, diffK_poly,
    TensorProduct.add_tmul, add_assoc]

def partialD (i : Bool) : L →+ L := TensorProduct.liftAddHom (onTensor i) (balanced i)

theorem partial_tmul (i : Bool) (a : K) (u : V) :
    partialD i (a ⊗ₜ[R] u) = diffK i a ⊗ₜ[R] u + a ⊗ₜ[R] d i u := rfl

theorem partial_loc (i : Bool) (u : V) : partialD i (loc u) = loc (d i u) := by
  have h : diffK i 1 = 0 := by simpa using! diffK_poly i 1
  change partialD i ((1 : K) ⊗ₜ[R] u) = (1 : K) ⊗ₜ[R] d i u
  rw [partial_tmul, h, TensorProduct.zero_tmul, zero_add]

theorem leibniz_K (i : Bool) (a : K) (u : L) :
    partialD i (a • u) = diffK i a • u + a • partialD i u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => erw [smul_add a u v, map_add, hu, hv, map_add, smul_add (diffK i a) u v, smul_add a (partialD i u) (partialD i v)]; abel
  | tmul b v =>
    rw [TensorProduct.smul_tmul', partial_tmul, partial_tmul]
    erw [smul_add a (diffK i b ⊗ₜ[R] v) (b ⊗ₜ[R] d i v)]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, diffK_mul,
      TensorProduct.add_tmul]
    abel

/-- The smallest polynomial submodule closed under both weak derivatives. -/
def Stable (U : Submodule R V) := ∀ i u, u ∈ U → d i u ∈ U

def generate (S : Set V) : Submodule R V where
  carrier := {u | ∀ U : Submodule R V, Stable U → S ⊆ U → u ∈ U}
  zero_mem' := fun U _ _ => U.zero_mem
  add_mem' := fun hu hv U hd hs => U.add_mem (hu U hd hs) (hv U hd hs)
  smul_mem' := fun p _ hu U hd hs => U.smul_mem p (hu U hd hs)

theorem gen_stable (S : Set V) : Stable (generate S) :=
  fun i u hu U hd hs => hd i u (hu U hd hs)

def cyclic (u : V) := generate {u}

def pre (W : Submodule K L) : Submodule R V := (W.restrictScalars R).comap loc

theorem cancel (W : Submodule K L) {u : V} (p : R) (hp : p ≠ 0)
    (h : p • u ∈ pre W) : u ∈ pre W := by
  change loc (p • u) ∈ W at h
  rw [loc_smul] at h
  have hn : ι p ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hp
  change loc u ∈ W
  simpa only [inv_smul_smul₀ hn] using! W.smul_mem (ι p)⁻¹ h

theorem c_mem (U : Submodule R V) {u : V} (c : ℂ) (h : u ∈ U) : c • u ∈ U := by
  rw [← C_act]
  exact U.smul_mem _ h

def delta (c : ℂ) : R := C c * X false - X true

theorem delta_ne (c : ℂ) : delta c ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.eval (fun i : Bool => if i then (1:ℂ) else 0)) h
  simp [delta] at e

theorem delta_act (c : ℂ) (u : V) :
    delta c • u = c • Xop u - Yop u := by
  rw [delta, sub_smul, mul_smul, C_act, X_act, X_act]
  rfl

variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Normal.Index s) ℝ (Normal.Space s))

def state : FullIndex k → V
  | .F => F s b
  | .T i => T s b i
  | .S i => S s b i
  | .M i => Weights.M s b i

def N := generate (Set.range (state s b))

theorem relation : ∑ i, delta (s.lam i) • Weights.M s b i = 0 := by
  simp_rw [delta_act]
  rw [Finset.sum_sub_distrib, ← map_sum, ← weight_xf]
  have h := congrArg Xop (weight_yf s b)
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [← h]
  exact sub_eq_zero.mpr (mult_comm _ _ _)

section Closure
variable {r : ℕ} (a : Spectrum (r+1))
  (e : OrthonormalBasis (Normal.Index a) ℝ (Normal.Space a))

def reduced : ReducedIndex (r+1) → V
  | .F => F a e
  | .T i => T a e i
  | .S i => S a e i
  | .M i => Weights.M a e (Fin.castSucc (n := r) i)

def span3 := Submodule.span K (Set.range fun j => loc (reduced a e j))

private theorem gen (j : ReducedIndex (r+1)) : reduced a e j ∈ pre (span3 a e) :=
  Submodule.subset_span (Set.mem_range_self j)

theorem all_M (i : Fin (r+1)) : Weights.M a e i ∈ pre (span3 a e) := by
  induction i using Fin.lastCases with
  | cast j => exact gen a e (.M j)
  | last =>
    apply cancel _ _ (delta_ne (a.lam (Fin.last r)))
    have h := relation a e
    rw [Fin.sum_univ_castSucc] at h
    rw [← add_eq_zero_iff_neg_eq.mp h]
    exact (pre _).neg_mem ((pre _).sum_mem fun j _ =>
      (pre _).smul_mem _ (gen a e (.M j)))

theorem density_mem : f a e ∈ pre (span3 a e) := by
  apply cancel _ (X false) (X_ne_zero _)
  rw [X_act]
  change Xop (f a e) ∈ _
  rw [weight_xf]
  exact (pre _).sum_mem fun i _ => all_M a e i

theorem F_mem (i : Bool) : d i (F a e) ∈ pre (span3 a e) := by
  apply cancel _ (X i) (X_ne_zero _)
  rw [X_act]
  cases i
  · change Xop (weak ex (F a e)) ∈ _
    rw [weight_x]
    exact (pre _).sum_mem fun j _ => gen a e (.T j)
  · change Yop (weak ey (F a e)) ∈ _
    rw [weight_y]
    exact (pre _).sum_mem fun j _ => c_mem _ _ (gen a e (.S j))

theorem My_mem (i : Fin (r+1)) : weak ey (Weights.M a e i) ∈ pre (span3 a e) := by
  apply cancel _ _ (delta_ne (a.lam i))
  rw [delta_act, Euler.equation10]
  exact (pre _).sub_mem (c_mem _ _ ((pre _).sum_mem fun j _ => all_M a e j))
    (c_mem _ _ (all_M a e i))

theorem derivative_mem (i : Bool) (j : ReducedIndex (r+1)) :
    d i (reduced a e j) ∈ pre (span3 a e) := by
  let U := pre (span3 a e)
  cases j with
  | F => exact F_mem a e i
  | T j =>
    cases i
    · change weak ex (T a e j) ∈ U
      rw [Weights.T_x]
      exact U.sub_mem (c_mem U _ (U.sub_mem (c_mem U _ (F_mem a e false))
        (gen a e (.T j)))) (c_mem U _ (all_M a e j))
    · change weak ey (T a e j) ∈ U
      rw [Weights.T_y]
      exact all_M a e j
  | S j =>
    cases i
    · exact all_M a e j
    · change weak ey (S a e j) ∈ U
      have hn : (a.lam j : ℂ) ≠ 0 := by exact_mod_cast a.lam_ne_zero j
      have h : (a.lam j : ℂ) • weak ey (S a e j) ∈ U := by
        rw [Weights.S_y]
        exact U.sub_mem (c_mem U _ (U.sub_mem (c_mem U _ (F_mem a e true))
          (gen a e (.S j)))) (all_M a e j)
      simpa only [inv_smul_smul₀ hn] using! c_mem U (a.lam j : ℂ)⁻¹ h
  | M j =>
    let l := Fin.castSucc (n := r) j
    cases i
    · change weak ex (Weights.M a e l) ∈ U
      rw [eq_sub_of_add_eq (transport a e l)]
      exact U.sub_mem (U.sub_mem (c_mem U _ (density_mem a e)) (c_mem U _ (all_M a e l)))
        (c_mem U _ (My_mem a e l))
    · exact My_mem a e l

theorem span_closed (i : Bool) {u : L} (h : u ∈ span3 a e) :
    partialD i u ∈ span3 a e := by
  unfold span3 at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    rw [partial_loc]
    exact derivative_mem a e i j
  | zero => rw [map_zero]; exact (span3 a e).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (span3 a e).add_mem hu hv
  | smul c u hu ih =>
    rw [leibniz_K]
    exact (span3 a e).add_mem ((span3 a e).smul_mem _ hu) ((span3 a e).smul_mem _ ih)

theorem localized_mem {u : V} (h : u ∈ N a e) : loc u ∈ span3 a e := by
  have hd : Stable (pre (span3 a e)) := by
    intro i v hv
    change loc (d i v) ∈ span3 a e
    rw [← partial_loc]
    exact span_closed a e i hv
  apply h (pre (span3 a e)) hd
  rintro _ ⟨j,rfl⟩
  cases j with
  | F => exact gen a e .F
  | T i => exact gen a e (.T i)
  | S i => exact gen a e (.S i)
  | M i => exact all_M a e i

/-- The injection into the ambient localization, by flatness of the fraction field. -/
def incl (U : Submodule R V) := U.subtype.baseChange K

theorem incl_injective (U : Submodule R V) : Function.Injective (incl U) :=
  Module.Flat.lTensor_preserves_injective_linearMap U.subtype U.subtype_injective

theorem localized_eq : LinearMap.range (incl (N a e)) = span3 a e := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact (span3 a e).add_mem hu hv
    | tmul c u =>
      rw [incl, LinearMap.baseChange_tmul]
      have h := (span3 a e).smul_mem c (localized_mem a e u.property)
      change c • ((1:K) ⊗ₜ[R] u.val) ∈ _ at h
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
      exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : reduced a e j ∈ N a e := by
      intro U _ hs
      apply hs
      cases j with
      | F => exact ⟨.F,rfl⟩
      | T i => exact ⟨.T i,rfl⟩
      | S i => exact ⟨.S i,rfl⟩
      | M i => exact ⟨.M (Fin.castSucc (n := r) i),rfl⟩
    exact ⟨(1:K) ⊗ₜ[R] (⟨_,hj⟩ : N a e), rfl⟩

theorem cyclic_le : cyclic (F a e) ≤ N a e := by
  intro u hu
  apply hu (N a e) (gen_stable _)
  apply Set.singleton_subset_iff.mpr
  exact fun U _ hs => hs ⟨.F,rfl⟩

def embed := (Submodule.inclusion (cyclic_le a e)).baseChange K

theorem embed_injective : Function.Injective (embed a e) :=
  Module.Flat.lTensor_preserves_injective_linearMap (Submodule.inclusion (cyclic_le a e))
    (Submodule.inclusion_injective _)

/-- The localized state module is finite dimensional, even if the displayed
    generators have additional relations over the rational function field. -/
theorem state_bound : Module.Finite K (K ⊗[R] ↥(N a e)) ∧
    Module.finrank K (K ⊗[R] ↥(N a e)) ≤ 3 * (r+1) := by
  let eqv := LinearEquiv.ofInjective (incl (N a e)) (incl_injective _)
  have hf : Module.Finite K ↥(span3 a e) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have : Module.Finite K ↥(LinearMap.range (incl (N a e))) := by
    rw [localized_eq]
    exact hf
  refine ⟨Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective, ?_⟩
  rw [eqv.finrank_eq, localized_eq]
  exact (finrank_range_le_card (R := K) (fun j => loc (reduced a e j))).trans_eq
    (reduced_card a)

/-- Theorem 5(ii): rank is the dimension of the localized cyclic Weyl module. -/
theorem rank_bound : Module.Finite K (K ⊗[R] ↥(cyclic (F a e))) ∧
    Module.finrank K (K ⊗[R] ↥(cyclic (F a e))) ≤ 3 * (r+1) := by
  obtain ⟨hf, hb⟩ := state_bound a e
  let := hf
  let : AddCommGroup (K ⊗[R] ↥(cyclic (F a e))) := Module.addCommMonoidToAddCommGroup K (M := _)
  let : AddCommGroup (K ⊗[R] ↥(N a e)) := Module.addCommMonoidToAddCommGroup K (M := _)
  exact ⟨FiniteDimensional.of_injective (embed a e) (embed_injective a e),
    (LinearMap.finrank_le_finrank_of_injective (embed_injective a e)).trans hb⟩

end Closure
end HGM.T5.Rank
