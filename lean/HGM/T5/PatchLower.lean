module
public import HGM.T5.PatchUpper
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Filter TopologicalSpace
open scoped Topology ENat
set_option maxHeartbeats 1000000
variable {n k : ℕ} {S : Set (Phase n)}

theorem dense_projection {X Y : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y] (f : X → Y) (hs : Function.Surjective f) :
    ∃ x, ∀ U ∈ 𝓝 x, closure (f '' U) ∈ 𝓝 (f x) := by
  let g := fun i : countableBasis X => (frontier (closure (f '' i.val)))ᶜ
  have hd : Dense (⋂ i, g i) := by
    refine dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) fun i y => ?_
    unfold g
    rw [closure_compl,interior_frontier isClosed_closure]
    exact id
  obtain ⟨y,hy⟩ := hd.nonempty
  obtain ⟨x,rfl⟩ := hs y
  refine ⟨x,fun U hU => ?_⟩
  obtain ⟨V,hV,hx,hvu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (mem_interior_iff_mem_nhds.mpr hU) isOpen_interior
  have hm := Set.mem_iInter.mp hy ⟨V,hV⟩
  have hi : f x ∈ interior (closure (f '' V)) := by
    by_contra he
    exact hm ⟨subset_closure (subset_closure (Set.mem_image_of_mem f hx)),he⟩
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hi)
    (closure_mono (Set.image_mono (hvu.trans interior_subset)))

def point (w : Vars n → ℂ) : Phase n :=
  (((w (false,.inl false),w (false,.inl true)),fun i => w (false,.inr i)),
    ((w (true,.inl false),w (true,.inl true)),fun i => w (true,.inr i)))

@[simp] theorem value_point (w : Vars n → ℂ) : value (point w) = w := by
  funext i
  rcases i with ⟨b,a|j⟩
  · cases b <;> cases a <;> rfl
  · cases b <;> rfl

abbrev Pol (k : ℕ) := MvPolynomial (Fin k) ℂ
abbrev Rel (k : ℕ) := Polynomial (Pol k)
def proj (p : Fin k → Poly n) (z : Phase n) : W k := fun i => eval z (p i)
def equation (q : Rel k) (u : W k × ℂ) : ℂ :=
  q.eval₂ (MvPolynomial.aeval u.1).toRingHom u.2

theorem normalization (L : Ideal (Poly n)) (hl : L ≠ ⊤) :
    ∃ (k : ℕ) (p : Fin k → Poly n) (q : Vars n → Rel k),
      ringKrullDim (Poly n ⧸ L) ≤ k ∧
      (∀ y : W k, ∃ z ∈ zeros eval L, proj p z = y) ∧
      (∀ i, (q i).Monic) ∧
      ∀ z ∈ zeros eval L, ∀ i, equation (q i) (proj p z,value z i) = 0 := by
  have := Ideal.Quotient.nontrivial_iff.mpr hl
  obtain ⟨k,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg ℂ (Poly n ⧸ L)
  let : Algebra (Pol k) (Poly n ⧸ L) := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Pol k) (Poly n ⧸ L) := ⟨hi⟩
  let m := Ideal.Quotient.mkₐ ℂ L
  choose p hp using fun i => Ideal.Quotient.mkₐ_surjective ℂ L (g (MvPolynomial.X i))
  choose q hq he using fun i : Vars n => Algebra.IsIntegral.isIntegral (R := Pol k)
    (m (MvPolynomial.X i))
  refine ⟨k,p,q,?_,?_,hq,?_⟩
  · let F : PrimeSpectrum (Poly n ⧸ L) → PrimeSpectrum (Pol k) :=
      PrimeSpectrum.comap g.toRingHom
    have hm : StrictMono F := by
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := Pol k)
        (show a.asIdeal < b.asIdeal from hab)
    have hd : ringKrullDim (Poly n ⧸ L) ≤ ringKrullDim (Pol k) :=
      Order.krullDim_le_of_strictMono F hm
    simpa [Pol,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field] using hd
  · intro y
    let P := MvPolynomial.vanishingIdeal ℂ {y}
    have : P.IsMaximal := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ) |>.mpr ⟨y,rfl⟩
    have hk : RingHom.ker (algebraMap (Pol k) (Poly n ⧸ L)) ≤ P := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective
        (algebraMap (Pol k) (Poly n ⧸ L)) from hg)]
      exact bot_le
    obtain ⟨Q,hQ,hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hk
    have hm : (Ideal.comap (Ideal.Quotient.mk L) Q).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨w,hw⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ) |>.mp hm
    have hz (a : Poly n) : m a ∈ Q ↔ eval (point w) a = 0 := by
      change a ∈ Ideal.comap (Ideal.Quotient.mk L) Q ↔ _
      rw [hw,MvPolynomial.mem_vanishingIdeal_singleton_iff,eval,value_point]
    refine ⟨point w,fun a ha => (hz a).mp ?_,?_⟩
    · change Ideal.Quotient.mk L a ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Q.zero_mem
    · funext i
      have ht : MvPolynomial.X i - MvPolynomial.C (y i) ∈ P := by
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp
      rw [← hP] at ht
      change g (MvPolynomial.X i - MvPolynomial.C (y i)) ∈ Q at ht
      have hmem : m (p i - MvPolynomial.C (y i)) ∈ Q := by
        rw [map_sub,show m (p i) = _ from hp i]
        simpa [m] using ht
      have hh := (hz _).mp hmem
      rw [map_sub,sub_eq_zero] at hh
      exact hh.trans (by simp [eval])
  · intro z hz i
    let e := Ideal.Quotient.liftₐ L (eval z) hz
    have hh : e.comp g = MvPolynomial.aeval (proj p z) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply,← hp j,MvPolynomial.aeval_X]
      rfl
    have ht := congrArg e (he i)
    change e.toRingHom ((q i).eval₂ g.toRingHom (m (MvPolynomial.X i))) = e 0 at ht
    rw [Polynomial.hom_eval₂,map_zero] at ht
    change (q i).eval₂ (e.comp g).toRingHom (eval z (MvPolynomial.X i)) = 0 at ht
    rw [hh,eval,MvPolynomial.aeval_X] at ht
    exact ht

theorem smooth_aeval {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E → ι → ℂ) (hv : ∀ i, ContDiff ℂ 1 fun x => v x i)
    (p : MvPolynomial ι ℂ) : ContDiff ℂ 1 fun x => MvPolynomial.aeval (v x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [contDiff_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.mul (hv i)

theorem smooth_value (i : Vars n) : ContDiff ℂ 1 fun z : Phase n => value z i := by
  rcases i with ⟨b,a|j⟩
  · cases b <;> cases a <;> simp [value] <;> fun_prop
  · cases b <;> simp [value] <;> fun_prop

theorem smooth_proj (p : Fin k → Poly n) : ContDiff ℂ 1 (proj p) :=
  contDiff_pi.mpr fun i => smooth_aeval value smooth_value (p i)

theorem smooth_equation (q : Rel k) : ContDiff ℂ 1 (equation q) := by
  unfold equation
  simp only [Polynomial.eval₂_eq_sum_range]
  apply ContDiff.sum
  intro i _
  exact (smooth_aeval (fun x : W k × ℂ => x.1) (fun i => by fun_prop)
    (q.coeff i)).mul (contDiff_snd.pow i)

def jet (q : Rel k) (m : ℕ) := (Polynomial.derivative^[m]) q

theorem simple_jet (q : Rel k) (x : W k × ℂ) (hm : q.Monic) (hz : equation q x = 0) :
    ∃ m, equation (jet q m) x = 0 ∧ equation (jet q (m+1)) x ≠ 0 := by
  let f : Pol k →+* ℂ := (MvPolynomial.aeval x.1).toRingHom
  have aux (p : Rel k) (hp : p.map f ≠ 0) (h : equation p x = 0) :
      ∃ m, equation (jet p m) x = 0 ∧ equation (jet p (m+1)) x ≠ 0 := by
    induction p using Polynomial.degree_lt_wf.induction with
    | h p ih =>
      by_cases he : equation p.derivative x = 0
      · have hn : p.derivative.map f ≠ 0 := by
          rw [← Polynomial.derivative_map]
          intro ht
          have h0 : (p.map f).eval x.2 = 0 := (Polynomial.eval_map _ _).trans h
          have hc := Polynomial.eq_C_of_derivative_eq_zero ht
          apply hp
          calc
            _ = _ := hc
            _ = 0 := by
              rw [hc,Polynomial.eval_C] at h0
              rw [h0, map_zero]
        obtain ⟨m,ha,hb⟩ := ih p.derivative (Polynomial.degree_derivative_lt
          (fun e => hp (by rw [e,Polynomial.map_zero]))) hn he
        exact ⟨m+1,by simpa only [jet,Function.iterate_succ_apply] using ha,
          by simpa only [jet,Function.iterate_succ_apply] using hb⟩
      · exact ⟨0,h,he⟩
  exact aux q (hm.map f).ne_zero hz

theorem root_branch (q : Rel k) (x : W k × ℂ)
    (hz : equation q x = 0) (hd : equation q.derivative x ≠ 0) :
    ∃ b : W k → ℂ, (∀ᶠ y in 𝓝 x.1, DifferentiableAt ℂ b y) ∧
      ∀ᶠ w in 𝓝 x, equation q w = 0 → b w.1 = w.2 := by
  let A := fderiv ℂ (equation q) x
  have ha : HasFDerivAt (equation q) A x :=
    ((smooth_equation q).differentiable one_ne_zero x).hasFDerivAt
  have h1 : A (0,1) = equation q.derivative x := by
    let f : Pol k →+* ℂ := (MvPolynomial.aeval x.1).toRingHom
    have h := ha.comp_hasDerivAt_of_eq x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)) rfl
    have h' := (q.map f).hasDerivAt x.2
    simp only [Polynomial.derivative_map,Polynomial.eval_map] at h'
    exact h.unique h'
  let F := fun w : W k × ℂ => (w.1,equation q w)
  let D := (ContinuousLinearMap.fst ℂ (W k) ℂ).prod A
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨v,c⟩ h
    have he : v = 0 := congrArg Prod.fst h
    subst v
    have ht : A (0,c) = 0 := congrArg Prod.snd h
    rw [show ((0,c) : W k × ℂ) = c • ((0,1) : W k × ℂ) by simp,map_smul,h1] at ht
    rw [smul_eq_mul] at ht
    rw [(mul_eq_zero.mp ht).resolve_right hd]
    rfl
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hF : ContDiffAt ℂ 1 F x := (contDiff_fst.prodMk (smooth_equation q)).contDiffAt
  have hf : HasFDerivAt F (e : _ →L[ℂ] _) x := hasFDerivAt_fst.prodMk ha
  let G := hF.localInverse hf one_ne_zero
  have hG : ContDiffAt ℂ 1 G (x.1,0) := by
    rw [← hz]
    exact hF.to_localInverse hf one_ne_zero
  have H : ContDiffAt ℂ 1 (fun y : W k => (G (y,0)).2) x.1 :=
    (hG.comp x.1 (contDiffAt_id.prodMk contDiffAt_const)).snd
  refine ⟨_,(H.eventually (by simp)).mono fun _ hy => hy.differentiableAt one_ne_zero,?_⟩
  filter_upwards [(hF.hasStrictFDerivAt hf one_ne_zero).eventually_left_inverse] with w hw
  intro he
  rw [← he]
  exact congrArg Prod.snd hw

/-- Mark each point with orders of differentiation turning its coordinate
relations into simple roots. The marks are discrete, even at a multiple root. -/
abbrev Marked (S : Set (Phase n)) (p : Fin k → Poly n) (q : Vars n → Rel k) :=
  {u : (Vars n → ℕ) × Phase n | u.2 ∈ S ∧ ∀ i,
    equation (jet (q i) (u.1 i)) (proj p u.2,value u.2 i) = 0 ∧
    equation (jet (q i) (u.1 i + 1)) (proj p u.2,value u.2 i) ≠ 0}

theorem lift_patch (hc : IsClosed S) (p : Fin k → Poly n) (q : Vars n → Rel k)
    (hs : ∀ y : W k, ∃ z ∈ S, proj p z = y) (hm : ∀ i, (q i).Monic)
    (he : ∀ z ∈ S, ∀ i, equation (q i) (proj p z,value z i) = 0) : Patch S k := by
  let X := Marked S p q
  let f : X → Phase n := fun u => u.val.2
  let r := proj p ∘ f
  have cf : Continuous f := continuous_snd.comp continuous_subtype_val
  have cp := (smooth_proj p).continuous
  have cr : Continuous r := cp.comp cf
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨z,hz,hy⟩ := hs y
    choose m h using fun i => simple_jet (q i) _ (hm i) (he z hz i)
    exact ⟨⟨(m,z),hz,h⟩,hy⟩
  obtain ⟨a,ha⟩ := dense_projection r hr
  let m := a.val.1
  choose b hb hu using fun i => root_branch (jet (q i) (m i))
    (r a,value (f a) i) (a.property.2 i).1
    (by rw [show (jet (q i) (m i)).derivative = jet (q i) (m i+1) from
          (Function.iterate_succ_apply' _ _ _).symm]
        exact (a.property.2 i).2)
  let F := fun y => point (n := n) (fun i => b i y)
  have hg : ∀ᶠ u in 𝓝 a, ∀ i, b i (r u) = value (f u) i := by
    apply eventually_all.mpr
    intro i
    have cm : Continuous (fun u : X => u.val.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    have hh : ∀ᶠ u in 𝓝 a, u.val.1 i = m i :=
      cm.continuousAt (isOpen_discrete {m i} |>.mem_nhds (show m i ∈ ({m i} : Set ℕ) by rfl))
    have ct : Continuous fun u => (r u,value (f u) i) :=
      cr.prodMk ((smooth_value i).continuous.comp cf)
    filter_upwards [hh, (ct.tendsto a).eventually (hu i)] with u h1 h2
    apply h2
    rw [← h1]
    exact (u.property.2 i).1
  let V := {u : X | ∀ i, b i (r u) = value (f u) i}
  let G := {t : W k × Phase n | t.2 ∈ S ∧ proj p t.2 = t.1}
  have hG : IsClosed G := (hc.preimage continuous_snd).inter
    (isClosed_eq (cp.comp continuous_snd) continuous_fst)
  have him : (fun y => (y,F y)) '' (r '' V) ⊆ G := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have hF : F (r u) = f u := by
      unfold F
      rw [funext (show ∀ i, b i (r u) = value (f u) i from hu)]
      rfl
    exact show F (r u) ∈ S ∧ proj p (F (r u)) = r u from
      by rw [hF]; exact ⟨u.property.1,rfl⟩
  have hev : ∀ᶠ y in 𝓝 (r a), F y ∈ S ∧ proj p (F y) = y ∧ DifferentiableAt ℂ F y := by
    filter_upwards [ha V hg,eventually_all.mpr hb] with y hy hb'
    have hd : DifferentiableAt ℂ F y := by
      unfold F point
      exact ((hb' _ |>.prodMk (hb' _)).prodMk (differentiableAt_pi.mpr fun i => hb' _)).prodMk
        ((hb' _ |>.prodMk (hb' _)).prodMk (differentiableAt_pi.mpr fun i => hb' _))
    have ht : (y,F y) ∈ G := closure_minimal him hG
      (mem_closure_image (continuousAt_id.prodMk hd.continuousAt) hy)
    exact ⟨ht.1,ht.2,hd⟩
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp hev
  exact ⟨U,F,proj p,ho,⟨_,hy⟩,fun y h => ⟨(hU h).1,(hU h).2.1,(hU h).2.2,
    (smooth_proj p).differentiable one_ne_zero _⟩⟩

theorem lower_patch (he : zeros eval (vanishing eval S) = S)
    (hd : (k : WithBot ℕ∞) ≤ ringKrullDim (Coordinate S)) : Patch S k := by
  have hn : Nontrivial (Coordinate S) :=
    zero_le_ringKrullDim_iff_nontrivial.mp ((Nat.cast_nonneg k).trans hd)
  obtain ⟨d,p,q,hk,hs,hm,hq⟩ := normalization (vanishing eval S)
    (Ideal.Quotient.nontrivial_iff.mp hn)
  have ht := lift_patch (zeros_closed eval eval_continuous _) p q hs hm hq
  rw [he] at ht
  exact patch_down ht (by exact_mod_cast hd.trans hk)

theorem algebraic_matches (he : zeros eval (vanishing eval S) = S) : Matches eval S :=
  fun _ => ⟨patch_dim,lower_patch he⟩

theorem prime_case (n : ℕ) : PrimeCase n := by
  intro L _ _
  apply algebraic_matches
  ext z
  constructor
  · intro hz a ha
    exact hz (mem_vanishing.mpr fun _ hy => hy ha)
  · exact fun hz _ ha => mem_vanishing.mp ha z hz


theorem phase_nullstellensatz (L : Ideal (Poly n)) :
    vanishing eval (zeros eval L) = L.radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) L]
  ext p
  rw [mem_vanishing,MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h w hw
    have hz : point w ∈ zeros eval L := by
      intro a ha
      change MvPolynomial.aeval (value (point w)) a = 0
      rw [value_point]
      exact hw a ha
    simpa [eval] using h (point w) hz
  · exact fun h z hz => h (value z) fun a ha => hz ha

theorem algebraic_dimension (he : zeros eval (vanishing eval S) = S) :
    Dimension S k ↔ ringKrullDim (Coordinate S) = k :=
  dim_exact (algebraic_matches he)

theorem algebraic_upper (he : zeros eval (vanishing eval S) = S) :
    Upper S k ↔ Module.supportDim (Poly n) (Coordinate S) ≤ k := by
  unfold Coordinate
  rw [Module.supportDim_quotient_eq_ringKrullDim]
  exact upper_iff_dim eval (algebraic_matches he) k

open Integration
variable (B C : Form n)

theorem characteristic_dimension (K : Ideal (Weyl B C)) :
    Dimension (characteristic B C K) k ↔
      ringKrullDim (Coordinate (characteristic B C K)) = k :=
  algebraic_dimension (total_algebraic B C K)

theorem total_support (K : Ideal (Weyl B C)) :
    Hol K ↔ Module.supportDim (Poly n) (Coordinate (characteristic B C K)) ≤ ↑(n+2) :=
  algebraic_upper (total_algebraic B C K)

theorem plane_support (L : Ideal D2) :
    Hol2 L ↔ Module.supportDim (Poly 0) (Coordinate (char2 L)) ≤ 2 :=
  algebraic_upper (plane_algebraic L)

def TotalGrowth : Prop := ∀ K : Ideal (Weyl B C), K ≠ ⊤ →
  GrowthSupport (totalIdeal B C K) (characteristic B C K)
def PlaneGrowth : Prop := ∀ L : Ideal D2, L ≠ ⊤ → GrowthSupport (planeIdeal L) (char2 L)

theorem bernstein_of_growth (h : TotalGrowth B C) : Symbols.Bernstein B C :=
  bernstein B C (total_comparison B C (prime_case n) h)

theorem oaku_of_growth (h : TotalGrowth B C) (p : PlaneGrowth) : Oaku B C :=
  oaku B C (total_comparison B C (prime_case n) h) (plane_comparison (prime_case 0) p)

end HGM.T5.DimensionBridge
