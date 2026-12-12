module

public import HGM.T5.Rank
public import HGM.T5.IntegrationIdeal

@[expose] public section
noncomputable section

namespace HGM.T5.CyclicBridge
open Integration Rank MvPolynomial
open scoped TensorProduct
attribute [local instance] Integration.dRing
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

theorem action_mem (p : R) : action p ∈ D2 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨.const c, LinearMap.ext fun u => ?_⟩
    exact (C_act c u).symm
  | add p q hp hq => rw [map_add]; exact D2.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply D2.mul_mem hp
    refine ⟨if i then .y else .x, LinearMap.ext fun u => ?_⟩
    cases i
    · exact (X_act false u).symm
    · exact (X_act true u).symm

def coeff : R →+* D2 := action.codRestrict D2 action_mem

theorem coeff_apply (p : R) (u : V) : (coeff p).val u = p • u := rfl

theorem deriv_apply (i : Bool) (u : V) :
    (if i then Word.dy else Word.dx).act u = d i u := by cases i <;> rfl

def orbit (u : V) : Submodule R V where
  carrier := LinearMap.range (evalAt u)
  zero_mem' := (LinearMap.range (evalAt u)).zero_mem
  add_mem' := (LinearMap.range (evalAt u)).add_mem
  smul_mem' p _ h := (LinearMap.range (evalAt u)).smul_mem (coeff p) h

theorem orbit_stable (u : V) : Stable (orbit u) := by
  intro i v hv
  rw [← deriv_apply]
  exact (LinearMap.range (evalAt u)).smul_mem (if i then Word.dy else Word.dx).op hv

theorem word_mem {U : Submodule R V} (h : Stable U) (w : Word) :
    ∀ v ∈ U, w.act v ∈ U := by
  induction w with
  | const c => exact fun _ hv => c_mem U c hv
  | x => intro v hv; simpa only [X_act, Bool.false_eq_true, ↓reduceIte, Word.act] using U.smul_mem (X false) hv
  | y => intro v hv; simpa only [X_act, ↓reduceIte, Word.act] using U.smul_mem (X true) hv
  | dx => exact fun v hv => h false v hv
  | dy => exact fun v hv => h true v hv
  | add _ _ ha hb => exact fun v hv => U.add_mem (ha v hv) (hb v hv)
  | mul _ _ ha hb => exact fun v hv => ha _ (hb v hv)

theorem cyclic_eq (u : V) : cyclic u = orbit u := by
  apply le_antisymm
  · intro v hv
    exact hv (orbit u) (orbit_stable u) (Set.singleton_subset_iff.mpr ⟨1,rfl⟩)
  · rintro _ ⟨⟨_,w,rfl⟩,rfl⟩ U h hs
    exact word_mem h w u (hs rfl)

/-- Restrict the left action along polynomial multiplication. -/
scoped instance quotientModule (u : V) : Module R (D2 ⧸ Ann2 u) :=
  Module.compHom _ coeff

def quotientEquiv (u : V) : (D2 ⧸ Ann2 u) ≃ₗ[R] ↥(cyclic u) :=
  let iso : (D2 ⧸ Ann2 u) ≃ₗ[R] ↥(orbit u) :=
    { toEquiv := (cyclicIso u).toEquiv
      map_add' := (cyclicIso u).map_add
      map_smul' := fun p q => (cyclicIso u).map_smul (coeff p) q }
  iso.trans (LinearEquiv.ofEq (orbit u) (cyclic u) (cyclic_eq u).symm)

def localized (u : V) :
    K ⊗[R] (D2 ⧸ Ann2 u) ≃ₗ[K] K ⊗[R] ↥(cyclic u) :=
  LinearEquiv.baseChange R K _ _ (quotientEquiv u)

/-- Theorem 5(ii), for the annihilator of the single global distribution. -/
theorem rank_bound {r : ℕ} (a : Spectrum (r+1))
    (e : OrthonormalBasis (Normal.Index a) ℝ (Normal.Space a)) :
    Module.Finite K (K ⊗[R] (D2 ⧸ Ann2 (Weights.F a e))) ∧
    Module.finrank K (K ⊗[R] (D2 ⧸ Ann2 (Weights.F a e))) ≤ 3 * (r+1) := by
  obtain ⟨hf,hb⟩ := Rank.rank_bound a e
  exact ⟨Module.Finite.equiv (localized _).symm, (localized _).finrank_eq.le.trans hb⟩

end HGM.T5.CyclicBridge
