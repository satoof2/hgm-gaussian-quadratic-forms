module
public import HGM.T5.DimensionBridge
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Symbols Filter Metric
open scoped Topology ENat
set_option maxHeartbeats 800000
variable {n k : ℕ} {S : Set (Phase n)}

/-- Schwarz on translated balls upgrades differentiability on a neighbourhood
to the two-point estimate required by the inverse function theorem. -/
theorem strict_of_complex {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {a : E} {A : E →L[ℂ] F} (ha : HasFDerivAt f A a)
    (hd : ∀ᶠ y in 𝓝 a, DifferentiableAt ℂ f y) : HasStrictFDerivAt f A a := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let g := fun z => f z - A z
  have he (z y : E) : g z - g y = f z - f y - A (z-y) := by
    unfold g
    rw [map_sub]
    abel
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (ha.isLittleO.bound (show 0 < ε/4 by positivity)))
  have hg (z : E) (hz : dist z a < r) : dist (g z) (g a) ≤ ε/4 * r := by
    rw [dist_eq_norm_sub,he]
    exact (h hz).2.trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm_sub]; exact hz.le) (by positivity))
  have hp : 0 < r/4 := by positivity
  filter_upwards [show ball (a,a) (r/4) ∈ 𝓝 (a,a) from ball_mem_nhds _ hp] with p hpa
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hpa
  have hy (z : E) (hz : z ∈ ball p.2 (r/2)) : dist z a < r := by
    rw [mem_ball] at hz
    linarith [dist_triangle z p.2 a,hpa.2]
  have h1 : DifferentiableOn ℂ g (ball p.2 (r/2)) :=
    fun z hz => ((h (hy z hz)).1.sub A.differentiableAt).differentiableWithinAt
  have h2 : Set.MapsTo g (ball p.2 (r/2)) (closedBall (g p.2) (ε*(r/2))) := by
    intro z hz
    rw [mem_closedBall]
    linarith [dist_triangle_right (g z) (g p.2) (g a),hg z (hy z hz),
      hg p.2 (by linarith [hpa.2])]
  have h3 : p.1 ∈ ball p.2 (r/2) := by
    rw [mem_ball]
    linarith [dist_triangle_right p.1 p.2 a,hpa.1,hpa.2]
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 h2 h3
  rw [mul_div_cancel_right₀ _ (by positivity : r/2 ≠ 0),dist_eq_norm_sub,he,
    dist_eq_norm_sub] at ht
  exact ht

def values (n : ℕ) : Phase n →ₗ[ℂ] (Vars n → ℂ) where
  toFun := value
  map_add' x y := by
    funext i
    rcases i with ⟨b,a|j⟩
    · cases a <;> cases b <;> rfl
    · cases b <;> rfl
  map_smul' c x := by
    funext i
    rcases i with ⟨b,a|j⟩
    · cases a <;> cases b <;> rfl
    · cases b <;> rfl

theorem linear_poly (A : Phase n →L[ℂ] W k) :
    ∃ p : Fin k → Poly n, ∀ z i, eval z (p i) = A z i := by
  have hi : Function.Injective (values n) := by
    intro x y h
    exact Prod.ext (Prod.ext (Prod.ext (congrFun h (false,.inl false))
      (congrFun h (false,.inl true))) (funext fun j => congrFun h (false,.inr j)))
      (Prod.ext (Prod.ext (congrFun h (true,.inl false))
      (congrFun h (true,.inl true))) (funext fun j => congrFun h (true,.inr j)))
  obtain ⟨b,hb⟩ := (values n).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let e := fun i : Vars n => b (Pi.single i 1)
  refine ⟨fun j => ∑ i, MvPolynomial.X i * MvPolynomial.C (A (e i) j),?_⟩
  intro z j
  have he : (∑ i, value z i • e i) = z := by
    have hx : (∑ i, value z i • (Pi.single i 1 : Vars n → ℂ)) = values n z := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,values]
    unfold e
    simp only [← map_smul,← map_sum,hx]
    exact DFunLike.congr_fun hb z
  calc
    _ = A (∑ i, value z i • e i) j := by simp [eval,map_sum,Finset.sum_apply]
    _ = _ := by rw [he]

def Chart (S : Set (Phase n)) (k : ℕ) : Prop :=
  ∃ (U : Set (W k)) (f : W k → Phase n) (p : Fin k → Poly n),
    IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, f x ∈ S ∧ ContinuousAt f x ∧
      ∀ i, eval (f x) (p i) = x i

theorem chart_of_patch (h : Patch S k) : Chart S k := by
  obtain ⟨U,f,g,ho,⟨x,hx⟩,hf⟩ := h
  let A := fderiv ℂ g (f x)
  let F := A ∘ f
  have he : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [ho.mem_nhds hx] with y hy using (hf y hy).2.1
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (hf x hx).2.2.2 (hf x hx).2.2.1, fderiv_id] at hh
  let e := ContinuousLinearEquiv.refl ℂ (W k)
  have hd : HasFDerivAt F (e : W k →L[ℂ] W k) x := by
    change HasFDerivAt F (ContinuousLinearMap.id ℂ (W k)) x
    rw [← hh]
    exact A.hasFDerivAt.comp x (hf x hx).2.2.1.hasFDerivAt
  have hs := strict_of_complex hd (by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact A.differentiableAt.comp y (hf y hy).2.2.1)
  let H := hs.toOpenPartialHomeomorph F
  obtain ⟨p,hp⟩ := linear_poly A
  refine ⟨H.target ∩ H.symm ⁻¹' U, f ∘ H.symm,p,H.isOpen_inter_preimage_symm ho,
    ⟨F x,hs.image_mem_toOpenPartialHomeomorph_target,?_⟩,?_⟩
  · change H.symm (H x) ∈ U
    rwa [H.left_inv hs.mem_toOpenPartialHomeomorph_source]
  · rintro y ⟨hy,hu⟩
    refine ⟨(hf _ hu).1,(hf _ hu).2.2.1.continuousAt.comp (H.continuousAt_symm hy),?_⟩
    intro i
    rw [hp]
    exact congrFun (H.right_inv hy) i

theorem Chart.union {T : Set (Phase n)} (h : Chart (S ∪ T) k) (hc : IsClosed S) :
    Chart S k ∨ Chart T k := by
  obtain ⟨U,f,p,ho,hn,hf⟩ := h
  by_cases e : Set.MapsTo f U S
  · exact .inl ⟨U,f,p,ho,hn,fun x hx => ⟨e hx,(hf x hx).2⟩⟩
  unfold Set.MapsTo at e
  push Not at e
  obtain ⟨x,hx,he⟩ := e
  have hn' : U ∩ f ⁻¹' Sᶜ ∈ 𝓝 x :=
    inter_mem (ho.mem_nhds hx) ((hf x hx).2.1 (hc.isOpen_compl.mem_nhds he))
  refine .inr ⟨interior (U ∩ f ⁻¹' Sᶜ),f,p,isOpen_interior,
    ⟨x, mem_interior_iff_mem_nhds.mpr hn'⟩,fun y hy => ?_⟩
  have a := interior_subset hy
  exact ⟨(hf y a.1).1.resolve_left a.2,(hf y a.1).2⟩

theorem slice (L : Ideal (Poly n)) (h : Chart (zeros eval L) (k+1)) :
    ∃ M : Ideal (Poly n), L < M ∧ Chart (zeros eval M) k := by
  obtain ⟨U,f,p,ho,⟨x,hx⟩,hf⟩ := h
  let a := p 0 - MvPolynomial.C (x 0)
  have hne : a ∉ L := by
    intro ha
    let u := fun c : ℂ => (Fin.cons c (Fin.tail x) : W (k+1))
    have hu : Continuous u := Continuous.finCons (A := fun _ => ℂ) continuous_id continuous_const
    have he : u ⁻¹' U = {x 0} := by
      apply Set.Subset.antisymm
      · intro c hc
        have hz : eval (f (u c)) a = 0 := (hf _ hc).1 ha
        unfold a at hz
        rw [map_sub,(hf _ hc).2.2] at hz
        simpa [eval,u] using sub_eq_zero.mp hz
      · apply Set.singleton_subset_iff.mpr
        change Fin.cons (x 0) (Fin.tail x) ∈ U
        simpa using hx
    exact not_isOpen_singleton _ (he ▸ ho.preimage hu)
  let M := L ⊔ Ideal.span {a}
  have hm : L < M := lt_of_le_not_ge le_sup_left fun hle =>
    hne (hle ((le_sup_right : Ideal.span {a} ≤ M) (Ideal.subset_span rfl)))
  let u := fun y : W k => (Fin.cons (x 0) y : W (k+1))
  have hu : Continuous u := Continuous.finCons (A := fun _ => ℂ) continuous_const continuous_id
  refine ⟨M,hm,u ⁻¹' U,f ∘ u,fun i => p i.succ,ho.preimage hu,
    ⟨Fin.tail x,by simpa [u] using hx⟩,fun y hy => ?_⟩
  obtain ⟨hz,hd,he⟩ := hf (u y) hy
  refine ⟨?_, hd.comp hu.continuousAt,fun i => ?_⟩
  · change L ⊔ Ideal.span {a} ≤ RingHom.ker (eval (f (u y))).toRingHom
    refine sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    change eval (f (u y)) a = 0
    unfold a
    rw [map_sub,he]
    simp [u,eval]
  · exact (he i.succ).trans (by simp [u])

theorem chart_dim (L : Ideal (Poly n)) (h : Chart (zeros eval L) k) :
    (k : WithBot ℕ∞) ≤ ringKrullDim (Poly n ⧸ L) := by
  induction L using (wellFounded_gt (α := Ideal (Poly n))).induction generalizing k with
  | h L ih =>
    have hn : L ≠ ⊤ := by
      obtain ⟨_,f,_,_,⟨x,hx⟩,hf⟩ := h
      intro ht
      have hh : eval (f x) 1 = 0 := (hf x hx).1 (show (1 : Poly n) ∈ L by rw [ht]; trivial)
      simp at hh
    by_cases hp : L.IsPrime
    · have := Ideal.Quotient.isDomain L
      cases k with
      | zero =>
        rw [Nat.cast_zero]
        exact ringKrullDim_nonneg_of_nontrivial
      | succ k =>
        obtain ⟨M,hm,hs⟩ := slice L h
        obtain ⟨a,ha,hl⟩ := Set.not_subset.mp (show ¬ (M : Set (Poly n)) ⊆ L from hm.not_ge)
        have he := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hm.le)
          (Ideal.Quotient.factor_surjective hm.le)
          (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk L a ≠ 0 from
            fun hz => hl (Ideal.Quotient.eq_zero_iff_mem.mp hz)))
          (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
        rw [Nat.cast_succ]
        exact (add_le_add_left (ih M hm hs) 1).trans he
    obtain ⟨a,ha,b,hb,hab⟩ := (Ideal.not_isPrime_iff.mp hp).resolve_left hn
    let add (x : Poly n) := L ⊔ Ideal.span {x}
    have lt (x : Poly n) (hx : x ∉ L) : L < add x := by
      refine lt_of_le_not_ge le_sup_left fun hle => hx (hle ?_)
      exact (le_sup_right : Ideal.span {x} ≤ add x) (Ideal.subset_span rfl)
    have he : zeros eval L = zeros eval (add a) ∪ zeros eval (add b) := by
      ext z
      have aux (x : Poly n) : z ∈ zeros eval (add x) ↔ z ∈ zeros eval L ∧ eval z x = 0 := by
        change L ⊔ Ideal.span {x} ≤ _ ↔ _
        rw [sup_le_iff, Ideal.span_le,Set.singleton_subset_iff]
        rfl
      rw [Set.mem_union,aux,aux,← and_or_left]
      exact ⟨fun hz => ⟨hz,mul_eq_zero.mp ((map_mul (eval z) a b).symm.trans (hz hab))⟩,And.left⟩
    rw [he] at h
    have lift (M : Ideal (Poly n)) (hm : L < M) (hs : Chart (zeros eval M) k) :
        (k : WithBot ℕ∞) ≤ ringKrullDim (Poly n ⧸ L) :=
      (ih M hm hs).trans (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hm.le)
        (Ideal.Quotient.factor_surjective hm.le))
    exact (h.union (zeros_closed eval eval_continuous _)).elim (lift _ (lt a ha)) (lift _ (lt b hb))

/-- This also applies to a patch lying entirely in the singular locus. -/
theorem patch_dim (h : Patch S k) : (k : WithBot ℕ∞) ≤ ringKrullDim (Coordinate S) := by
  apply chart_dim
  apply chart_of_patch
  exact h.mono fun z hz _ ha => mem_vanishing.mp ha z hz

def PrimeLower (n : ℕ) : Prop :=
  ∀ L : Ideal (Poly n), L.IsPrime → (zeros eval L).Infinite →
    ∀ k : ℕ, (k : WithBot ℕ∞) ≤ ringKrullDim (Coordinate (zeros eval L)) → Patch (zeros eval L) k

theorem prime_iff : PrimeCase n ↔ PrimeLower n :=
  ⟨fun h L hp hi k => (h L hp hi k).mpr,fun h L hp hi k => ⟨patch_dim,h L hp hi k⟩⟩
end HGM.T5.DimensionBridge
