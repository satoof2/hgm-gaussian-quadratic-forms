module

public import HGM.T5.PBWOrder
public import Mathlib.Data.Finsupp.PWO

@[expose] public section
noncomputable section
namespace HGM.T5.PBWOrder
open DifferentialPBW WeylAlgebra

variable {σ : Type} {C E : ℕ} {p r : Pair σ}

def weight (C : ℕ) (p : Pair σ) := size p + C * ord p

@[simp] theorem weight_add (C : ℕ) (a b : Pair σ) :
    weight C (a+b) = weight C a + weight C b := by
  simp only [weight, size_add, ord_add, Nat.mul_add]
  ac_rfl

variable [Fintype σ] (I : Ideal (WeylAlgebra ℂ σ))

def cut (C : ℕ) (p : Pair σ) : Submodule ℂ (WeylAlgebra ℂ σ ⧸ I) :=
  Submodule.span ℂ (q I '' {r | key r < key p ∧ weight C r ≤ weight C p})

theorem cut_mem (h : key r < key p) (hw : weight C r ≤ weight C p) :
    q I r ∈ cut I C p :=
  Submodule.subset_span ⟨r,⟨h,hw⟩,rfl⟩

theorem cut_mono (h : C ≤ E) : cut I C p ≤ cut I E p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,⟨hr,hw⟩,rfl⟩
  apply cut_mem I hr
  obtain ⟨d,rfl⟩ := exists_add_of_le h
  unfold weight at *
  rw [Nat.add_mul,Nat.add_mul,← add_assoc,← add_assoc]
  exact Nat.add_le_add hw (Nat.mul_le_mul_left _ (ord_le hr))

theorem cut_le (h : key r < key p) (hw : weight C r ≤ weight C p) :
    cut I C r ≤ cut I C p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,⟨ha,hwa⟩,rfl⟩
  exact cut_mem I (lt_trans ha h) (hwa.trans hw)

/-- A drop in order pays for any finite increase in total degree. -/
theorem exists_cut (hp : Bad I p) : ∃ C, q I p ∈ cut I C p := by
  unfold Bad earlier at hp
  generalize q I p = x at hp ⊢
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    refine ⟨size r,cut_mem I hr ?_⟩
    unfold weight
    rcases (ord_le hr).eq_or_lt with he | hl
    · rw [he]
      exact Nat.add_le_add_right (size_le hr he) _
    · have h := Nat.mul_le_mul_left (size r) (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at h
      omega
  | zero => exact ⟨0,zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨max a b,add_mem (cut_mono I (le_max_left a b) ha)
      (cut_mono I (le_max_right a b) hb)⟩
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,(cut I a p).smul_mem c ha⟩

/-- A generator acts by translation of exponents up to controlled lower terms. -/
theorem translate (a : Pair σ) (T : WeylAlgebra ℂ σ)
    (err : ∀ r, T • q I r - q I (a+r) ∈ cut I C (a+r))
    (hp : q I p ∈ cut I C p) : q I (a+p) ∈ cut I C (a+p) := by
  have h : T • q I p ∈ cut I C (a+p) := by
    unfold cut at hp
    generalize q I p = x at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,⟨hr,hw⟩,rfl⟩ := hx
      have hl := key_add a hr
      have he : weight C (a+r) ≤ weight C (a+p) := by
        rw [weight_add,weight_add]
        exact Nat.add_le_add_left hw _
      simpa only [sub_add_cancel] using
        add_mem (cut_le I hl he (err r)) (cut_mem I hl he)
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact (cut I C (a+p)).smul_mem c hx
  simpa only [sub_sub_cancel] using sub_mem h (err p)

def dx (i : σ) : Pair σ := (Finsupp.single i 1,0)
def dd (i : σ) : Pair σ := (0,Finsupp.single i 1)

theorem shift_X (i : σ) (hp : q I p ∈ cut I C p) :
    q I (dx i+p) ∈ cut I C (dx i+p) := by
  refine translate I _ (X ℂ i) ?_ hp
  rintro ⟨α,β⟩
  unfold q
  rw [← map_smul, smul_eq_mul]
  simp only [dx, Prod.mk_add_mk, zero_add, universalPbwBasis_apply, XMonomial_add,
    XMonomial_single_one, mul_assoc, sub_self, zero_mem]

theorem shift_D (i : σ) (hp : q I p ∈ cut I C p) :
    q I (dd i+p) ∈ cut I C (dd i+p) := by
  refine translate I _ (D ℂ i) ?_ hp
  rintro ⟨α,β⟩
  unfold q
  rw [← map_smul, smul_eq_mul,D_basis,map_add,map_nsmul]
  simp only [dd, Prod.mk_add_mk, zero_add, add_sub_cancel_left]
  apply Submodule.smul_of_tower_mem
  apply cut_mem I
  · apply key_lt_iff.mpr
    left
    simp [ord]
  · have h : (α - Finsupp.single i 1).degree ≤ α.degree :=
      Finsupp.degree_mono tsub_le_self
    simp only [weight,size,ord,map_add,Finsupp.degree_single,Nat.mul_add,Nat.mul_one]
    omega

private theorem shift_many (f : (σ →₀ ℕ) →+ Pair σ)
    (hs : ∀ i r, q I r ∈ cut I C r →
      q I (f (Finsupp.single i 1)+r) ∈ cut I C (f (Finsupp.single i 1)+r))
    (a : σ →₀ ℕ) (hp : q I p ∈ cut I C p) :
    q I (f a+p) ∈ cut I C (f a+p) := by
  induction a using Finsupp.induction₂ with
  | zero => simpa using hp
  | add_single i n a _ hnz ih =>
    clear hnz
    rw [add_comm a, map_add, add_assoc]
    induction n with
    | zero => simpa using ih
    | succ n hn =>
      rw [add_comm n 1,Finsupp.single_add,map_add,add_assoc]
      exact hs i _ hn

theorem shift (a : Pair σ) (hp : q I p ∈ cut I C p) :
    q I (a+p) ∈ cut I C (a+p) := by
  obtain ⟨α,β⟩ := a
  let x : (σ →₀ ℕ) →+ Pair σ := AddMonoidHom.inl _ _
  let d : (σ →₀ ℕ) →+ Pair σ := AddMonoidHom.inr _ _
  have hd := shift_many I d (fun i _ => shift_D I i) β hp
  have hx := shift_many I x (fun i _ => shift_X I i) α hd
  rwa [← add_assoc,show x α + d β = (α,β) by
    change (α, (0 : σ →₀ ℕ)) + (0,β) = _
    simp] at hx

theorem shift_le (h : p ≤ r) (hp : q I p ∈ cut I C p) :
    q I r ∈ cut I C r := by
  have e : (r.1 - p.1, r.2 - p.2) + p = r :=
    Prod.ext (tsub_add_cancel_of_le h.1) (tsub_add_cancel_of_le h.2)
  simpa only [e] using shift I (r.1 - p.1, r.2 - p.2) hp

/-- Minimality here uses componentwise comparison, not the reduction order. -/
theorem finite_minimal : {p | Minimal (Bad I) p}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (Bad I))

/-- A single weight works for every leading exponent of the left ideal. -/
theorem uniform : ∃ C, ∀ p, Bad I p → q I p ∈ cut I C p := by
  classical
  let s := (finite_minimal I).toFinset
  have hs (r) : r ∈ s ↔ Minimal (Bad I) r := Set.Finite.mem_toFinset _
  have hex (r) : ∃ C, Bad I r → q I r ∈ cut I C r := by
    by_cases h : Bad I r
    · obtain ⟨c,hc⟩ := exists_cut I h
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose c hc using hex
  refine ⟨s.sup c,fun p hp => ?_⟩
  obtain ⟨r,hr,hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE {r | Bad I r}).exists_le_minimal
    (a := p) hp
  exact shift_le I hr (cut_mono I (Finset.le_sup (f := c) ((hs r).mpr hm)) (hc r hm.1))

end HGM.T5.PBWOrder
