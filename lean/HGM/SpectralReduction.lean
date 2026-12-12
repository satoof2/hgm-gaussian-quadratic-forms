module

public import HGM.Probability
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace HGM.Normal.Spectral

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (h : B.PosDef)

/-- Distinct eigenvalues, with repetitions removed before sorting. -/
def values := Finset.univ.image h.isHermitian.eigenvalues

def sorted : Fin (values h).card ≃o values h :=
  (values h).orderIsoOfFin rfl

def block (j : Fin n) : Fin (values h).card :=
  (sorted h).symm ⟨h.isHermitian.eigenvalues j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem sorted_block (j : Fin n) :
    (sorted h (block h j)).val = h.isHermitian.eigenvalues j := by
  unfold block
  rw [OrderIso.apply_symm_apply]

theorem block_surjective : Function.Surjective (block h) := by
  intro i
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (sorted h i).property
  exact ⟨j, (sorted h).injective (Subtype.ext ((sorted_block h j).trans hj))⟩

variable (hk : 2 ≤ (values h).card)

/-- Multiplicity counts the indices of the spectral theorem basis in each block. -/
def spectrum : Spectrum (values h).card where
  two_le := hk
  lam i := sorted h i
  pos i := by
    obtain ⟨j, rfl⟩ := block_surjective h i
    rw [sorted_block]
    exact h.eigenvalues_pos j
  ordered := fun _ _ hij => (sorted h).strictMono hij
  mult i := Fintype.card {j // block h j = i}
  mult_pos i := by
    obtain ⟨j, hj⟩ := block_surjective h i
    exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩

def indices : Index (spectrum h hk) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun i => (Fintype.equivFin {j // block h j = i}).symm)).trans
    (Equiv.sigmaFiberEquiv (block h))

theorem eigenvalue_indices (j : Index (spectrum h hk)) :
    h.isHermitian.eigenvalues (indices h hk j) = (spectrum h hk).lam j.1 := by
  rw [← sorted_block]
  have e : block h (indices h hk j) = j.1 :=
    ((Fintype.equivFin {l // block h l = j.1}).symm j.2).property
  rw [e]
  rfl

theorem total : (spectrum h hk).n = n := by
  rw [← card_index, Fintype.card_congr (indices h hk), Fintype.card_fin]

def basis : OrthonormalBasis (Index (spectrum h hk)) ℝ (Vec (Fin n)) :=
  h.isHermitian.eigenvectorBasis.reindex (indices h hk).symm

theorem eigenvector (j : Index (spectrum h hk)) :
    B.toEuclideanLin (basis h hk j) = (spectrum h hk).lam j.1 • basis h hk j := by
  rw [basis, OrthonormalBasis.reindex_apply, Equiv.symm_symm, ← eigenvalue_indices]
  exact PiLp.ext fun i => congrFun (h.isHermitian.mulVec_eigenvectorBasis (indices h hk j)) i

def coordinates : Vec (Fin n) ≃ₗᵢ[ℝ] Space (spectrum h hk) := (basis h hk).repr

theorem X_coordinates (x : Vec (Fin n)) :
    X (spectrum h hk) (EuclideanSpace.basisFun _ ℝ) (coordinates h hk x) = ‖x‖ ^ 2 := by
  rw [X_eq, LinearIsometryEquiv.norm_map]

theorem Y_coordinates (x : Vec (Fin n)) :
    Y (spectrum h hk) (EuclideanSpace.basisFun _ ℝ) (coordinates h hk x) =
      ⟪B.toEuclideanLin x, x⟫_ℝ := by
  let e := coordinates h hk
  let A := e.toLinearEquiv.toLinearMap.comp
    (B.toEuclideanLin.comp e.symm.toLinearEquiv.toLinearMap)
  rw [Y_eq _ _ A]
  · change ⟪e (B.toEuclideanLin (e.symm (e x))), e x⟫_ℝ = _
    rw [e.symm_apply_apply, e.inner_map_map]
  · intro j
    have he : EuclideanSpace.basisFun _ ℝ j = e (basis h hk j) := by
      rw [EuclideanSpace.basisFun_apply, show e = (basis h hk).repr from rfl,
        OrthonormalBasis.repr_self]
    rw [he]
    change e (B.toEuclideanLin (e.symm (e _))) = _
    rw [e.symm_apply_apply, eigenvector, map_smul]

theorem standard_coordinates :
    MeasurePreserving (coordinates h hk) (standard (Fin n)) (standard (Index (spectrum h hk))) := by
  let e := coordinates h hk
  have hm := e.measurePreserving
  have hp : Continuous (pdf (ι := Index (spectrum h hk))) := by unfold pdf; fun_prop
  have hd : ∀ x, pdf x = pdf (e x) := by
    intro x
    simp only [pdf, e.norm_map, Fintype.card_congr (indices h hk)]
  refine ⟨hm.measurable, ?_⟩
  ext s hs
  unfold standard
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (hm.measurable hs)]
  simp_rw [hd]
  exact hm.lintegral_comp (hp.measurable.ennreal_ofReal.indicator hs)

/-- Joint CDF in the original coordinates of the matrix B. -/
def matrixCDF (B : Matrix (Fin n) (Fin n) ℝ) (x y : ℝ) :=
  (standard (Fin n)).real {z | ‖z‖ ^ 2 ≤ x ∧ ⟪B.toEuclideanLin z, z⟫_ℝ ≤ y}

theorem matrixCDF_eq (x y : ℝ) :
    matrixCDF B x y = F (spectrum h hk) (EuclideanSpace.basisFun _ ℝ) x y := by
  let s := spectrum h hk
  let b := EuclideanSpace.basisFun (Index s) ℝ
  have he : coordinates h hk ⁻¹' event s b x y =
      {z | ‖z‖ ^ 2 ≤ x ∧ ⟪B.toEuclideanLin z, z⟫_ℝ ≤ y} := by
    ext z
    simp only [Set.mem_preimage, event, Set.mem_ofPred_eq, b, s, X_coordinates, Y_coordinates]
  unfold matrixCDF F Measure.real
  rw [← he, (standard_coordinates h hk).measure_preimage (measurable_event s b x y).nullMeasurableSet]

end HGM.Normal.Spectral
