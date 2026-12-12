module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Basic
public import HGM.T5.OrderComparison
public import HGM.T5.IntegrationIdeal
public import HGM.T5.IntegrationGrowth
public import HGM.T5.Bernstein
import all HGM.T5.Bernstein

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Integration Filter
open scoped Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

section Growth
open WeylAlgebra
variable {K σ : Type} [Field K] [Fintype σ] [CharZero K]
  (I : Ideal (WeylAlgebra K σ))

omit [Fintype σ] [CharZero K] in
/-- The position of [1] controls the shift from the cyclic filtration. -/
theorem shift {Γ : ℕ → Submodule K (WeylAlgebra K σ ⧸ I)}
    (h : IsBernsteinFiltration K σ Γ) (he : (⨆ k, Γ k) = ⊤) :
    ∃ r, ∀ k, Bernstein.step I k ≤ Γ (k+r) := by
  have hm : I.mkQ 1 ∈ ⨆ k, Γ k := by rw [he]; trivial
  obtain ⟨r,hr⟩ := (Submodule.mem_iSup_of_directed Γ h.mono.directed_le).mp hm
  refine ⟨r,fun k => ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have ht := h.smul_mem hp hr
  rw [← map_smul,smul_eq_mul,mul_one] at ht
  exact ht

omit [Fintype σ] [CharZero K] in
theorem growth_of_filtration {Γ : ℕ → Submodule K (WeylAlgebra K σ ⧸ I)}
    (h : IsBernsteinFiltration K σ Γ) (he : (⨆ k, Γ k) = ⊤)
    (hf : ∀ k, Module.Finite K (Γ k)) {C k₀ d : ℕ}
    (hb : ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k+1)^d) :
    Bernstein.Growth I d := by
  obtain ⟨r,hr⟩ := shift I h he
  refine ⟨C * (r+1)^d,k₀,fun k hk => ?_⟩
  have := hf (k+r)
  apply (Submodule.finrank_mono (hr k)).trans
  apply (hb (k+r) (by omega)).trans
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

theorem holonomic_iff :
    IsHolonomic K σ (WeylAlgebra K σ ⧸ I) ↔ Bernstein.Growth I (Fintype.card σ) := by
  rw [isHolonomic_iff]
  constructor
  · rintro ⟨Γ,hΓ⟩
    obtain ⟨h,he,hf,_,_,hb⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
    exact growth_of_filtration I h he hf hb
  · exact fun h => ⟨_,Bernstein.holonomicFiltration I h⟩

end Growth

variable {n d k : ℕ} {S T : Set (Phase n)}
def Upper (S : Set (Phase n)) (d : ℕ) := ∀ k, Patch S k → k ≤ d

theorem patch_zero : Patch S 0 ↔ S.Nonempty := by
  constructor
  · rintro ⟨_,_,_,_,⟨x,hx⟩,h⟩
    exact ⟨_,(h x hx).1⟩
  · rintro ⟨p,hp⟩
    exact ⟨Set.univ,fun _ => p,fun _ => 0,isOpen_univ,Set.univ_nonempty,
      fun _ _ => ⟨hp,Subsingleton.elim _ _,differentiableAt_const _,differentiableAt_const _⟩⟩

theorem patch_down (h : Patch S d) (hk : k ≤ d) : Patch S k := by
  obtain ⟨U,f,g,ho,⟨x,hx⟩,hf⟩ := h
  have hr : Module.finrank ℂ (W k) ≤ Module.finrank ℂ (W d) := by simpa [W] using hk
  obtain ⟨a,ha⟩ := finrank_le_iff_exists_linearMap.mp hr
  obtain ⟨b,hb⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let A := fun y => a y + x
  let G := fun z => b (g z - x)
  have da : Differentiable ℂ A := a.toContinuousLinearMap.differentiable.add_const _
  refine ⟨A ⁻¹' U, f ∘ A, G, ho.preimage da.continuous, ⟨0,by simpa [A] using hx⟩,?_⟩
  intro y hy
  obtain ⟨hs,he,df,dg⟩ := hf (A y) hy
  refine ⟨hs,?_,df.comp _ (da _),b.toContinuousLinearMap.differentiableAt.comp _ (dg.sub_const x)⟩
  change b (g (f (A y)) - x) = y
  rw [he,show A y = a y + x from rfl,add_sub_cancel_right]
  exact DFunLike.congr_fun hb y

theorem ambient (S : Set (Phase n)) : Upper S ((n+2)+(n+2)) := by
  rintro k ⟨U,f,g,ho,⟨x,hx⟩,h⟩
  have he : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [ho.mem_nhds hx] with y hy using (h y hy).2.1
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (h x hx).2.2.2 (h x hx).2.2.1, fderiv_id] at hh
  have hi := LinearMap.injective_of_comp_eq_id (fderiv ℂ f x).toLinearMap
    (fderiv ℂ g (f x)).toLinearMap (congrArg ContinuousLinearMap.toLinearMap hh)
  simpa [W,Phase,Module.finrank_prod,Nat.add_comm] using LinearMap.finrank_le_finrank_of_injective hi

theorem dimension_exists (h : S.Nonempty) : ∃ d, Dimension S d := by
  classical
  have hn : ∃ d, Patch S d := ⟨0,patch_zero.mpr h⟩
  exact ⟨_,Nat.findGreatest_spec (ambient S _ hn.choose_spec) hn.choose_spec,
    fun k hk => Nat.le_findGreatest (ambient S k hk) hk⟩

theorem upper_union (hs : IsClosed S) : Upper (S ∪ T) d ↔ Upper S d ∧ Upper T d := by
  constructor
  · exact fun h => ⟨fun i p => h i (p.mono Set.subset_union_left),
      fun i p => h i (p.mono Set.subset_union_right)⟩
  · exact fun h i p => (p.union hs).elim (h.1 i) (h.2 i)

theorem upper_finite_union {ι : Type} (s : Finset ι) (V : ι → Set (Phase n))
    (hc : ∀ i ∈ s, IsClosed (V i)) :
    Upper (⋃ i ∈ s, V i) d ↔ ∀ i ∈ s, Upper (V i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, IsEmpty.forall_iff,
      implies_true, iff_true]
    rintro _ ⟨_,_,_,_,⟨x,hx⟩,h⟩
    exact ((h x hx).1).elim
  | @insert a s _ ih =>
    simp only [Finset.set_biUnion_insert,Finset.forall_mem_insert] at hc ⊢
    rw [upper_union hc.1, ih hc.2]

theorem char_top (B C : Form n) : characteristic B C ⊤ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have hh := hz (algebraMap ℂ (Weyl B C) 1) (by trivial) _ _ (Order.scalar 1)
  exact one_ne_zero hh

theorem plane_top : char2 ⊤ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  exact one_ne_zero (hz (.const 1) (by trivial) _ _ (Grade.const 1))

section Compare
variable {σ : Type} [Fintype σ] (I : Ideal (WeylAlgebra ℂ σ))

/-- The outstanding comparison, expressed by upper bounds so that the zero
quotient does not need a fictitious nonempty patch. -/
def Compare (S : Set (Phase n)) : Prop := ∀ d, Bernstein.Growth I d ↔ Upper S d

omit [Fintype σ] in
theorem least_iff (h : Compare I S) (hn : S.Nonempty) :
    IsLeast {m | Bernstein.Growth I m} d ↔ Dimension S d := by
  constructor
  · intro hl
    obtain ⟨m,hm,hu⟩ := dimension_exists hn
    exact ⟨patch_down hm (hl.2 ((h m).mpr hu)),(h d).mp hl.1⟩
  · rintro ⟨hd,hu⟩
    exact ⟨(h d).mpr hu,fun m hm => (h m).mp hm d hd⟩

theorem patch_lower (h : Compare I S) (hi : I ≠ ⊤) (hc : 0 < Fintype.card σ) :
    Patch S (Fintype.card σ) := by
  by_contra hn
  have hu : Upper S (Fintype.card σ - 1) := by
    intro k hk
    have : ¬ Fintype.card σ ≤ k := fun he => hn (patch_down hk he)
    omega
  have := Bernstein.lower I hi ((h _).mpr hu)
  omega

theorem upper_iff_holonomic (h : Compare I S) :
    Upper S (Fintype.card σ) ↔ WeylAlgebra.IsHolonomic ℂ σ (WeylAlgebra ℂ σ ⧸ I) :=
  (h _).symm.trans (holonomic_iff I).symm

end Compare

open OrderComparison

variable (B C : Form n)

attribute [local instance] OrderComparison.weylRing Integration.dRing
abbrev totalIdeal (K : Ideal (Weyl B C)) := pull (totalEquiv B C).toRingEquiv K
abbrev planeIdeal (J : Ideal D2) := pull planeEquiv.toRingEquiv J

theorem integration_ideal (K : Ideal (Weyl B C)) :
    planeIdeal (J K) = IntegrationGrowth.J (totalIdeal B C K) := by
  ext a
  exact member7 B C K a

theorem pull_colon {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) (K : Ideal S) (r : S) :
    pull e (colon K r) = colon (pull e K) (e.symm r) := by
  ext p
  change e p * r ∈ K ↔ e (p * e.symm r) ∈ K
  rw [map_mul,e.apply_symm_apply]

theorem colon_holonomic {σ : Type} [Fintype σ] (I : Ideal (WeylAlgebra ℂ σ))
    (h : WeylAlgebra.IsHolonomic ℂ σ (WeylAlgebra ℂ σ ⧸ I)) (r : WeylAlgebra ℂ σ) :
    WeylAlgebra.IsHolonomic ℂ σ (WeylAlgebra ℂ σ ⧸ colon I r) := by
  obtain ⟨f,hf,_⟩ := colon_embedding I r
  exact IntegrationGrowth.of_injective f hf h

def TotalComparison : Prop :=
  ∀ K : Ideal (Weyl B C), Compare (totalIdeal B C K) (characteristic B C K)

def PlaneComparison : Prop := ∀ L : Ideal D2, Compare (planeIdeal L) (char2 L)

theorem total_hol (h : TotalComparison B C) (K : Ideal (Weyl B C)) :
    Hol K ↔ WeylAlgebra.IsHolonomic ℂ (IntegrationGrowth.Idx n)
      (IntegrationGrowth.A ℂ n ⧸ totalIdeal B C K) := by
  have ht := upper_iff_holonomic _ (h K)
  rw [show Fintype.card (IntegrationGrowth.Idx n) = n+2 by
    simp [IntegrationGrowth.Idx,Nat.add_comm]] at ht
  exact ht

theorem plane_hol (h : PlaneComparison) (L : Ideal D2) :
    Hol2 L ↔ WeylAlgebra.IsHolonomic ℂ Bool (IntegrationGrowth.P ℂ ⧸ planeIdeal L) := by
  have ht := upper_iff_holonomic _ (h L)
  rw [Fintype.card_bool] at ht
  exact ht

theorem bernstein (h : TotalComparison B C) : Symbols.Bernstein B C := by
  intro K hn
  have hi : totalIdeal B C K ≠ ⊤ := by
    intro he
    have hm : (1 : IntegrationGrowth.A ℂ n) ∈ totalIdeal B C K := by rw [he]; trivial
    change totalEquiv B C 1 ∈ K at hm
    rw [map_one] at hm
    exact (Submodule.Quotient.nontrivial_iff.mp hn) ((Ideal.eq_top_iff_one K).mpr hm)
  have hc : Fintype.card (IntegrationGrowth.Idx n) = n+2 := by
    simp [IntegrationGrowth.Idx,Nat.add_comm]
  rw [← hc]
  exact patch_lower _ (h K) hi (by omega)

theorem oaku (h : TotalComparison B C) (p : PlaneComparison) : Oaku B C := by
  intro K hk
  apply (plane_hol p (J K)).mpr
  rw [integration_ideal]
  exact IntegrationGrowth.integration _ ((total_hol B C h K).mp hk)

theorem subClosed (h : TotalComparison B C) : SubClosed B C := by
  intro K hk r
  apply (total_hol B C h _).mpr
  unfold totalIdeal
  rw [pull_colon]
  exact colon_holonomic _ ((total_hol B C h _).mp hk) _

theorem planeClosed (p : PlaneComparison) : PlaneClosed := by
  intro L hl r
  apply (plane_hol p _).mpr
  unfold planeIdeal
  rw [pull_colon]
  exact colon_holonomic _ ((plane_hol p _).mp hl) _

theorem source_dimension (h : TotalComparison B C)
    (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) :
    Dimension (characteristic B C (I B C)) (n+2) :=
  Symbols.holonomic B C hB hC (bernstein B C h)

open HGM.Normal GA Push
open scoped RealInnerProductSpace

theorem corollary5_of_compare (h : TotalComparison B C) (p : PlaneComparison)
    (hB : B.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric)
    (pos : ∀ w ≠ 0, 0 < ⟪w,B w⟫) :
    HolDist (regular (complex_local (local_cdf (forms_smooth B C).continuous))) :=
  Integration.corollary5 (oaku B C h p) hB hC pos

theorem theorem5_one_of_compare (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))
    (h : TotalComparison (ident (N s)) (diag s)) (p : PlaneComparison) :
    HolDist (Weights.F s b) ∧ ∀ i, HolDist (Weights.G s b i) ∧
      HolDist (Weights.T s b i) ∧ HolDist (Weights.S s b i) ∧ HolDist (Weights.M s b i) :=
  Integration.theorem5_one s b (oaku _ _ h p) (subClosed _ _ h) (planeClosed p)

section Components
open scoped ENat
variable {R : Type} [CommRing R]

private theorem dim_le (L : Ideal R) (a : WithBot ℕ∞) :
    ringKrullDim (R ⧸ L) ≤ a ↔
      ∀ p : PrimeSpectrum R, L ≤ p.asIdeal → (Order.coheight p : WithBot ℕ∞) ≤ a := by
  rw [ringKrullDim_quotient, Order.krullDim_eq_iSup_coheight, iSup_le_iff]
  have he (p : PrimeSpectrum.zeroLocus (R := R) L) :
      Order.coheight p = Order.coheight p.val := by
    refine Order.coheight_eq_of_strictMono (fun q => q.val) (fun _ _ h => h) ?_ p
    intro q b h
    have hq : L ≤ q.val.asIdeal := q.property
    exact ⟨⟨b,hq.trans (show q.val.asIdeal ≤ b.asIdeal from h.le)⟩,h,rfl⟩
  simp only [he]
  exact ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h p.val p.property⟩

theorem dim_inf (L M : Ideal R) : ringKrullDim (R ⧸ (L ⊓ M : Ideal R)) =
    max (ringKrullDim (R ⧸ L)) (ringKrullDim (R ⧸ M)) := by
  apply le_antisymm
  · rw [dim_le]
    intro p hp
    rcases p.isPrime.inf_le.mp hp with hl | hm
    · exact (dim_le L _).mp (le_max_left _ _) p hl
    · exact (dim_le M _).mp (le_max_right _ _) p hm
  · rw [max_le_iff,dim_le,dim_le]
    have h := (dim_le (L ⊓ M) _).mp le_rfl
    exact ⟨fun p hp => h p (inf_le_left.trans hp), fun p hp => h p (inf_le_right.trans hp)⟩

variable [Algebra ℂ R] (ev : Phase n → R →ₐ[ℂ] ℂ)

/-- For polynomial evaluation these are the functions vanishing on S. -/
def vanishing (S : Set (Phase n)) : Ideal R := ⨅ z ∈ S, RingHom.ker (ev z).toRingHom

def Matches (S : Set (Phase n)) : Prop :=
  ∀ k : ℕ, Patch S k ↔ (k : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ vanishing ev S)

theorem matches_union (hc : IsClosed S) (hs : Matches ev S) (ht : Matches ev T) :
    Matches ev (S ∪ T) := by
  have hi : vanishing ev (S ∪ T) = vanishing ev S ⊓ vanishing ev T := by
    unfold vanishing
    rw [iInf_union]
  intro k
  rw [hi,dim_inf,le_max_iff,← hs,← ht]
  exact ⟨fun h => h.union hc,fun h => h.elim (fun p => p.mono Set.subset_union_left)
    (fun p => p.mono Set.subset_union_right)⟩

theorem matches_empty : Matches ev ∅ := by
  intro k
  have he : vanishing ev ∅ = ⊤ := by simp [vanishing]
  rw [he,ringKrullDim_eq_bot_of_subsingleton]
  constructor
  · rintro ⟨_,_,_,_,⟨x,hx⟩,h⟩
    exact ((h x hx).1).elim
  · intro h
    exact False.elim ((not_le_of_gt (WithBot.bot_lt_coe (k : ℕ∞))) h)

theorem matches_singleton (z : Phase n) : Matches ev {z} := by
  have he : vanishing ev {z} = RingHom.ker (ev z).toRingHom := by simp [vanishing]
  have hs : Function.Surjective (ev z).toRingHom :=
    fun c => ⟨algebraMap ℂ R c,(ev z).commutes c⟩
  intro k
  rw [he,ringKrullDim_eq_of_ringEquiv ((ev z).toRingHom.quotientKerEquivOfSurjective hs),
    ringKrullDim_eq_zero_of_field]
  cases k with
  | zero => simp [patch_zero]
  | succ k =>
    have hn : ¬ Patch ({z} : Set (Phase n)) (k+1) := by
      intro h
      obtain ⟨U,f,g,ho,⟨x,hx⟩,hf⟩ := patch_down h (show 1 ≤ k+1 by omega)
      have eq (y) (hy : y ∈ U) : g z = y := by
        rw [← (show f y = z from (hf y hy).1)]
        exact (hf y hy).2.1
      have heq : U = {x} := Set.Subset.antisymm
        (fun y hy => (eq y hy).symm.trans (eq x hx)) (Set.singleton_subset_iff.mpr hx)
      exact not_isOpen_singleton x (heq ▸ ho)
    simp [hn]

theorem matches_finite (hs : S.Finite) : Matches ev S := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact matches_empty ev
  | @insert z S _ _ ih =>
    rw [Set.insert_eq]
    exact matches_union ev isClosed_singleton (matches_singleton ev z) ih


def zeros (L : Ideal R) : Set (Phase n) := {z | L ≤ RingHom.ker (ev z).toRingHom}

theorem zeros_closed (hc : ∀ a, Continuous fun z => ev z a) (L : Ideal R) :
    IsClosed (zeros ev L) := by
  have he : zeros ev L = ⋂ a ∈ L, {z | ev z a = 0} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h a ha => h ha,fun h _ ha => h _ ha⟩
  rw [he]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (hc a) continuous_const

/-- Reduction includes patches contained entirely in intersections of components. -/
theorem matches_of_prime [IsNoetherianRing R] (hc : ∀ a, Continuous fun z => ev z a)
    (hp : ∀ L : Ideal R, L.IsPrime → Matches ev (zeros ev L)) (L : Ideal R) :
    Matches ev (zeros ev L) := by
  induction L using (wellFounded_gt (α := Ideal R)).induction with
  | h L ih =>
    by_cases h : L.IsPrime
    · exact hp L h
    rcases Ideal.not_isPrime_iff.mp h with rfl | ⟨a,ha,b,hb,hab⟩
    · have he : zeros ev ⊤ = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro z hz
        have hz' : ev z 1 = 0 := hz (show (1 : R) ∈ (⊤ : Ideal R) by trivial)
        simp at hz'
      rw [he]
      exact matches_empty ev
    let add (x : R) := L ⊔ Ideal.span {x}
    have lt (x : R) (hx : x ∉ L) : L < add x := by
      refine lt_of_le_not_ge le_sup_left fun hle => hx (hle ?_)
      exact (le_sup_right : Ideal.span {x} ≤ add x) (Ideal.subset_span rfl)
    have he : zeros ev L = zeros ev (add a) ∪ zeros ev (add b) := by
      ext z
      have aux (x : R) : z ∈ zeros ev (add x) ↔ z ∈ zeros ev L ∧ ev z x = 0 := by
        change L ⊔ Ideal.span {x} ≤ _ ↔ _
        rw [sup_le_iff, Ideal.span_le,Set.singleton_subset_iff]
        rfl
      rw [Set.mem_union,aux,aux,← and_or_left]
      exact ⟨fun hz => ⟨hz,mul_eq_zero.mp ((map_mul (ev z) a b).symm.trans (hz hab))⟩,And.left⟩
    rw [he]
    exact matches_union ev (zeros_closed ev hc _) (ih _ (lt a ha)) (ih _ (lt b hb))

theorem upper_iff_dim (h : Matches ev S) (d : ℕ) :
    Upper S d ↔ ringKrullDim (R ⧸ vanishing ev S) ≤ d := by
  have he : Upper S d ↔ ¬ Patch S (d+1) := by
    constructor
    · intro hu hp
      exact Nat.not_succ_le_self _ (hu _ hp)
    · intro hn i hi
      exact le_of_not_gt fun hlt => hn (patch_down hi hlt)
  rw [he,h,Nat.cast_add,Nat.cast_one,ENat.WithBot.add_one_le_iff,not_lt]

theorem compare_of_krull {σ : Type} (I : Ideal (WeylAlgebra ℂ σ))
    (h : Matches ev S)
    (hg : ∀ d : ℕ, Bernstein.Growth I d ↔ ringKrullDim (R ⧸ vanishing ev S) ≤ d) :
    Compare I S := fun d => (hg d).trans (upper_iff_dim ev h d).symm

end Components

theorem compare_zero (σ : Type) (n : ℕ) :
    Compare (⊤ : Ideal (WeylAlgebra ℂ σ)) (∅ : Set (Phase n)) := by
  intro d
  constructor
  · rintro _ _ ⟨_,_,_,_,⟨x,hx⟩,h⟩
    exact ((h x hx).1).elim
  · intro _
    refine ⟨0,0,fun k _ => ?_⟩
    simp [Module.finrank_zero_of_subsingleton]


section Polynomial
open scoped ENat

abbrev Vars (n : ℕ) := Bool × IntegrationGrowth.Idx n
abbrev Poly (n : ℕ) := MvPolynomial (Vars n) ℂ

def value (z : Phase n) (i : Vars n) : ℂ :=
  let w := if i.1 then z.2 else z.1
  match i.2 with
  | .inl false => w.1.1
  | .inl true => w.1.2
  | .inr j => w.2 j

def eval (z : Phase n) : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval (value z)

theorem eval_continuous (p : Poly n) : Continuous fun z => eval z p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eval,continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [eval,MvPolynomial.aeval_X]
    rcases i with ⟨b,a|i⟩
    · cases b <;> cases a <;> simp [value] <;> fun_prop
    · cases b <;> simp [value] <;> fun_prop

def indet (b : Bool) (i : IntegrationGrowth.Idx n) : Poly n := MvPolynomial.X (b,i)

theorem order_poly {P : Op n} {p : Sym n} (h : Order B C k P p) :
    ∃ a : Poly n, ∀ z, eval z a = p z := by
  induction h with
  | scalar c => exact ⟨MvPolynomial.C c,by simp [eval]⟩
  | x =>
    refine ⟨indet false (.inl false) - ∑ i, ∑ j, MvPolynomial.C (coeff B i j) *
      (indet false (.inr i) * indet false (.inr j)),?_⟩
    simp [quad,eval,indet,value,map_sum]
  | y =>
    refine ⟨indet false (.inl true) - ∑ i, ∑ j, MvPolynomial.C (coeff C i j) *
      (indet false (.inr i) * indet false (.inr j)),?_⟩
    simp [quad,eval,indet,value,map_sum]
  | w i => exact ⟨indet false (.inr i), by simp [eval,indet,value]⟩
  | grad R i =>
    refine ⟨2 * ∑ j, MvPolynomial.C (coeff R i j) * indet false (.inr j),?_⟩
    simp [Symbols.grad,eval,indet,value,map_sum]
  | x' => exact ⟨indet true (.inl false), by simp [eval,indet,value]⟩
  | y' => exact ⟨indet true (.inl true), by simp [eval,indet,value]⟩
  | w' i => exact ⟨indet true (.inr i), by simp [eval,indet,value]⟩
  | up => exact ⟨0,by simp⟩
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨a+b,by simp [ha,hb]⟩
  | mul _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨a*b,by simp [ha,hb]⟩

theorem grade_poly {w : Word} {p : Sym 0} (h : Grade k w p) :
    ∃ a : Poly 0, ∀ z, eval z a = p z := by
  induction h with
  | const c => exact ⟨MvPolynomial.C c,by simp [eval]⟩
  | x => exact ⟨indet false (.inl false), by simp [eval,indet,value]⟩
  | y => exact ⟨indet false (.inl true), by simp [eval,indet,value]⟩
  | dx => exact ⟨indet true (.inl false), by simp [eval,indet,value]⟩
  | dy => exact ⟨indet true (.inl true), by simp [eval,indet,value]⟩
  | promote => exact ⟨0,by simp⟩
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨a+b,by simp [ha,hb]⟩
  | mul _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨a*b,by simp [ha,hb]⟩

theorem mem_vanishing {a : Poly n} :
    a ∈ vanishing eval S ↔ ∀ z ∈ S, eval z a = 0 := by
  simp only [vanishing,Ideal.mem_iInf,RingHom.mem_ker]
  rfl

theorem total_algebraic (K : Ideal (Weyl B C)) :
    zeros eval (vanishing eval (characteristic B C K)) = characteristic B C K := by
  ext z
  constructor
  · intro hz P hp k p h
    obtain ⟨a,ha⟩ := order_poly B C h
    rw [← ha]
    exact hz (mem_vanishing.mpr fun y hy => (ha y).trans (hy P hp k p h))
  · exact fun hz _ ha => mem_vanishing.mp ha z hz

theorem plane_algebraic (L : Ideal D2) :
    zeros eval (vanishing eval (char2 L)) = char2 L := by
  ext z
  constructor
  · intro hz w hw k p h
    obtain ⟨a,ha⟩ := grade_poly h
    rw [← ha]
    exact hz (mem_vanishing.mpr fun y hy => (ha y).trans (hy w hw k p h))
  · exact fun hz _ ha => mem_vanishing.mp ha z hz

/-- Only positive-dimensional irreducible cases need further geometric work. -/
def PrimeCase (n : ℕ) : Prop :=
  ∀ L : Ideal (Poly n), L.IsPrime → (zeros eval L).Infinite → Matches eval (zeros eval L)

theorem geometric (hp : PrimeCase n) (he : zeros eval (vanishing eval S) = S) :
    Matches eval S := by
  rw [← he]
  apply matches_of_prime eval eval_continuous
  intro L hL
  rcases (zeros eval L).finite_or_infinite with hf | hi
  · exact matches_finite eval hf
  · exact hp L hL hi

end Polynomial

section Support
open scoped ENat
variable {σ : Type}

/-- This is the reduced coordinate ring of the concrete characteristic set.
Its identification with the support of the order-graded module is still required. -/
abbrev Coordinate (S : Set (Phase n)) := Poly n ⧸ vanishing eval S

def GrowthSupport (I : Ideal (WeylAlgebra ℂ σ)) (S : Set (Phase n)) : Prop :=
  ∀ d : ℕ, Bernstein.Growth I d ↔ Module.supportDim (Poly n) (Coordinate S) ≤ d

theorem compare_of_support (I : Ideal (WeylAlgebra ℂ σ)) (hp : PrimeCase n)
    (he : zeros eval (vanishing eval S) = S) (hg : GrowthSupport I S) :
    Compare I S := by
  apply compare_of_krull eval I (geometric hp he)
  intro d
  rw [hg d]
  unfold Coordinate
  rw [Module.supportDim_quotient_eq_ringKrullDim]

theorem dim_exact (h : Matches eval S) :
    Dimension S d ↔ ringKrullDim (Coordinate S) = d := by
  change Patch S d ∧ Upper S d ↔ _
  rw [h d,upper_iff_dim eval h d, and_comm, ← le_antisymm_iff]

theorem least_support [Fintype σ] (I : Ideal (WeylAlgebra ℂ σ))
    (hi : I ≠ ⊤) (hc : 0 < Fintype.card σ)
    (hp : PrimeCase n) (he : zeros eval (vanishing eval S) = S)
    (hg : GrowthSupport I S) :
    IsLeast {m | Bernstein.Growth I m} d ↔
      Module.supportDim (Poly n) (Coordinate S) = d := by
  have h := compare_of_support I hp he hg
  have hn := patch_zero.mp (patch_down (patch_lower I h hi hc) (Nat.zero_le _))
  rw [least_iff I h hn, dim_exact (geometric hp he)]
  unfold Coordinate
  rw [Module.supportDim_quotient_eq_ringKrullDim]

theorem total_comparison (hp : PrimeCase n)
    (hg : ∀ K : Ideal (Weyl B C), K ≠ ⊤ →
      GrowthSupport (totalIdeal B C K) (characteristic B C K)) :
    TotalComparison B C := by
  intro K
  by_cases ht : K = ⊤
  · subst K
    have he : totalIdeal B C ⊤ = ⊤ := by ext; exact iff_of_true (by trivial) (by trivial)
    rw [he,char_top]
    exact compare_zero _ _
  exact compare_of_support _ hp (total_algebraic B C K) (hg K ht)

theorem plane_comparison (hp : PrimeCase 0)
    (hg : ∀ L : Ideal D2, L ≠ ⊤ → GrowthSupport (planeIdeal L) (char2 L)) :
    PlaneComparison := by
  intro L
  by_cases ht : L = ⊤
  · subst L
    have he : planeIdeal ⊤ = ⊤ := by ext; exact iff_of_true (by trivial) (by trivial)
    rw [he,plane_top]
    exact compare_zero _ _
  exact compare_of_support _ hp (plane_algebraic L) (hg L ht)

end Support
end HGM.T5.DimensionBridge
