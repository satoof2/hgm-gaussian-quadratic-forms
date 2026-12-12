module
public import HGM.T5.PatchLower

@[expose] public section
noncomputable section
namespace HGM.T5.DimensionBridge
open Module MvPolynomial
open scoped ENat
set_option maxHeartbeats 600000

section Integral
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra.IsIntegral A R]

/-- Lift chains by going up, starting at any prime above the head. -/
theorem integral_dim (hi : Function.Injective (algebraMap A R)) :
    ringKrullDim A ≤ ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap A R)
  have hu (p : PrimeSpectrum A) (I : Ideal R) (h : I.under A ≤ p.asIdeal) :
      ∃ q : PrimeSpectrum R, I ≤ q.asIdeal ∧ f q = p := by
    obtain ⟨Q,hQ,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal I h
    exact ⟨⟨Q,hp⟩,hQ,PrimeSpectrum.ext he⟩
  have hm : StrictMono f := fun a b h => Ideal.IsIntegral.under_lt_under
    (R := A) (show a.asIdeal < b.asIdeal from h)
  have hg (a : PrimeSpectrum R) (b : PrimeSpectrum A) (h : f a < b) :
      ∃ c, a < c ∧ f c = b := by
    obtain ⟨c,hc,he⟩ := hu b a.asIdeal h.le
    exact ⟨c,lt_of_le_of_ne hc (fun e => h.ne (e ▸ he)),he⟩
  unfold ringKrullDim
  rw [Order.krullDim_eq_iSup_coheight,Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun p => ?_
  have hb : (⊥ : Ideal R).under A ≤ p.asIdeal := by
    change RingHom.ker (algebraMap A R) ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  obtain ⟨q,_,rfl⟩ := hu p ⊥ hb
  rw [← Order.coheight_eq_of_strictMono f hm hg]
  exact le_iSup (fun a : PrimeSpectrum R => (Order.coheight a : WithBot ℕ∞)) q
end Integral

section Blocks
variable {k l : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
  (g : Pol k →ₐ[ℂ] R) (v : Fin l → R)

def block (m : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ {x | ∃ (i : Fin l) (p : Pol k), p.totalDegree ≤ m ∧ g p * v i = x}

theorem block_mono : Monotone (block g v) := by
  intro a b hab
  apply Submodule.span_mono
  rintro _ ⟨i,p,h,rfl⟩
  exact ⟨i,p,h.trans hab,rfl⟩

theorem block_mul (a b : ℕ) {p : Pol k} (hp : p.totalDegree ≤ a)
    {x : R} (hx : x ∈ block g v b) : g p * x ∈ block g v (a+b) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | mem _ h =>
    obtain ⟨i,q,hq,rfl⟩ := h
    exact Submodule.subset_span ⟨i,p*q,(totalDegree_mul ..).trans (add_le_add hp hq),
      by rw [map_mul,mul_assoc]⟩

theorem block_bound (m : ℕ) :
    Module.Finite ℂ (block g v m) ∧ finrank ℂ (block g v m) ≤ l * (m+1)^k := by
  let e (w : Fin k → Fin (m+1)) : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (w i).val)
  let V (a : Fin l × (Fin k → Fin (m+1))) := g (monomial (e a.2) 1) * v a.1
  have h : block g v m ≤ Submodule.span ℂ (Set.range V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,p,hp,rfl⟩
    have hh := (mem_restrictDegree _ _ _).mp
      (restrictTotalDegree_le_restrictDegree _ _ m ((mem_restrictTotalDegree _ _ _).mpr hp))
    rw [p.as_sum,map_sum,Finset.sum_mul]
    apply Submodule.sum_mem
    intro a ha
    let w := fun j => (⟨a j,Nat.lt_succ_of_le (hh a ha j)⟩ : Fin (m+1))
    have he : e w = a := by ext; rfl
    have hv : g (monomial a 1) * v i ∈ Submodule.span ℂ (Set.range V) := by
      apply Submodule.subset_span
      exact ⟨(i,w),by simp [V,he]⟩
    simpa [← smul_mul_assoc,← map_smul] using
      (Submodule.smul_mem (Submodule.span ℂ (Set.range V)) (p.coeff a) hv)
  have := Module.Finite.span_of_finite ℂ (Set.finite_range V)
  exact ⟨Submodule.finiteDimensional_of_le h,(Submodule.finrank_mono h).trans
    ((finrank_range_le_card (R := ℂ) V).trans (by simp))⟩

theorem block_exists [Algebra (Pol k) R] (h : Submodule.span (Pol k) (Set.range v) = ⊤)
    (hg : algebraMap (Pol k) R = g.toRingHom)
    (x : R) : ∃ m, x ∈ block g v m := by
  have hx : x ∈ Submodule.span (Pol k) (Set.range v) := by rw [h]; trivial
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,zero_mem _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨max a b,add_mem (block_mono g v (le_max_left _ _) ha)
      (block_mono g v (le_max_right _ _) hb)⟩
  | smul p _ _ ha =>
    obtain ⟨a,ha⟩ := ha
    rw [Algebra.smul_def,hg]
    exact ⟨_,block_mul g v _ a le_rfl ha⟩
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨_,Submodule.subset_span ⟨i,1,le_rfl,by simp⟩⟩

theorem block_action {x : R} {m : ℕ} (h : ∀ i, x * v i ∈ block g v m)
    {b : ℕ} {y : R} (hy : y ∈ block g v b) : x * y ∈ block g v (b+m) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  | mem _ hy =>
    obtain ⟨i,p,hp,rfl⟩ := hy
    rw [mul_left_comm]
    exact block_mul g v b m hp (h i)

end Blocks

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℂ R]
/-- Bound simultaneous monomials in finitely many elements of an affine algebra. -/
def pieces (f : MvPolynomial ι ℂ →ₐ[ℂ] R) (m : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ {x | ∃ a : ι →₀ ℕ, a.degree ≤ m ∧ f (monomial a 1) = x}

theorem comm_growth [Nontrivial R] [Algebra.FiniteType ℂ R]
    (f : MvPolynomial ι ℂ →ₐ[ℂ] R) {d : ℕ} (hd : ringKrullDim R ≤ d) :
    ∃ C : ℕ, ∀ m, Module.Finite ℂ (pieces f m) ∧ finrank ℂ (pieces f m) ≤ C * (m+1)^d := by
  obtain ⟨k,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℂ R
  let : Algebra (Pol k) R := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Pol k) R := ⟨hf.to_isIntegral⟩
  have : Module.Finite (Pol k) R := hf
  have hkd : k ≤ d := by
    have hh := (integral_dim (A := Pol k) (R := R) hg).trans hd
    simp [Pol,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field] at hh
    exact_mod_cast hh
  obtain ⟨l,v,hv⟩ := Module.Finite.exists_fin (R := Pol k) (M := R)
  have he := block_exists g v hv rfl
  obtain ⟨b,hb⟩ := he 1
  choose c hc using fun ij : ι × Fin l => he (f (MvPolynomial.X ij.1) * v ij.2)
  let M := Finset.univ.sup c
  have hx (i : ι) (j : Fin l) : f (MvPolynomial.X i) * v j ∈ block g v M :=
    block_mono g v (Finset.le_sup (f := c) (Finset.mem_univ (i,j))) (hc (i,j))
  have hmon (a : ι →₀ ℕ) : f (monomial a 1) ∈ block g v (b+a.degree*M) := by
    induction a using Finsupp.induction₂ with
    | zero => simpa using hb
    | add_single i t a ha ht ih =>
      rw [monomial_add_single,map_mul,map_pow,map_add,Finsupp.degree_single]
      clear ht
      induction t with
      | zero => simp [ih]
      | succ t ih' =>
        rw [pow_succ,← mul_assoc,mul_comm _ (f (MvPolynomial.X i))]
        rw [Nat.add_succ,Nat.succ_mul,← add_assoc]
        exact block_action g v (hx i) ih'
  refine ⟨l*(b+M+1)^d,fun m => ?_⟩
  have hle : pieces f m ≤ block g v (b+m*M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact block_mono g v (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _) (hmon a)
  obtain ⟨hfin,hbound⟩ := block_bound g v (b+m*M)
  refine ⟨Submodule.finiteDimensional_of_le hle,(Submodule.finrank_mono hle).trans
    (hbound.trans ?_)⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) hkd).trans
    (Nat.pow_le_pow_left (by nlinarith) _))

open Symbols
variable {n : ℕ}

/-- Control even the nonreduced quotient by the patch bound on its zero set. -/
theorem quotient_growth (L : Ideal (Poly n)) (hl : L ≠ ⊤) {d : ℕ}
    (h : Upper (zeros eval L) d) :
    ∃ C : ℕ, ∀ m, Module.Finite ℂ (pieces (Ideal.Quotient.mkₐ ℂ L) m) ∧
      finrank ℂ (pieces (Ideal.Quotient.mkₐ ℂ L) m) ≤ C * (m+1)^d := by
  have := Ideal.Quotient.nontrivial_iff.mpr hl
  apply comm_growth
  have he : zeros eval (vanishing eval (zeros eval L)) = zeros eval L := by
    ext z
    exact ⟨fun hz p hp => hz (mem_vanishing.mpr (fun y hy => hy hp)),
      fun hz p hp => mem_vanishing.mp hp z hz⟩
  have hd := (algebraic_upper he).mp h
  unfold Coordinate at hd
  rw [Module.supportDim_quotient_eq_ringKrullDim, phase_nullstellensatz,
    ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical] at hd
  rwa [ringKrullDim_quotient]

end HGM.T5.DimensionBridge
