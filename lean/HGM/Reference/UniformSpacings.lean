module
public import HGM.Fourier.Spline
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section
noncomputable section
open MeasureTheory Set HGM.Normal HGM.Normal.Simplex
open scoped ENNReal
namespace HGM.Reference.UniformSpacings
variable {n : ℕ}

def cube (n : ℕ) := Set.pi univ (fun _ : Fin n => Ioo (0:ℝ) 1)
def iid (n : ℕ) : Measure (E n) := volume.restrict (cube n)
def order (x : E n) := x ∘ Tuple.sort x

theorem order_perm (x : E n) (σ : Equiv.Perm (Fin n)) :
    order (x ∘ σ) = order x := Tuple.comp_perm_comp_sort_eq_comp_sort

theorem measurable_order : Measurable (order (n := n)) := by
  intro S hS
  have e : order ⁻¹' S = ⋃ σ : Equiv.Perm (Fin n),
      {x : E n | Monotone (x ∘ σ)} ∩ (fun x => x ∘ σ) ⁻¹' S := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    exact ⟨fun h => ⟨Tuple.sort x, Tuple.monotone_sort _, h⟩, fun ⟨σ,h,hx⟩ =>
      by rw [order, ← Tuple.comp_sort_eq_comp_iff_monotone.mpr h]; exact hx⟩
  rw [e]
  apply MeasurableSet.iUnion
  intro σ
  apply MeasurableSet.inter _ ((show Measurable (fun x : E n => x ∘ σ) by
    exact Measurable.of_eval fun i => measurable_pi_apply (σ i)) hS)
  simp only [Monotone, Function.comp_apply, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

theorem iid_product (n : ℕ) :
    iid n = Measure.pi (fun _ : Fin n => volume.restrict (Ioo (0:ℝ) 1)) :=
  Measure.restrict_pi_pi _ _

instance (n : ℕ) : IsProbabilityMeasure (iid n) := by
  constructor
  rw [iid, Measure.restrict_apply_univ, cube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioo]

def chamber (n : ℕ) := cube n ∩ {x : E n | StrictMono x}

theorem chamber_meas (n : ℕ) : MeasurableSet (chamber n) := by
  apply MeasurableSet.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  simp only [StrictMono, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem perm_pres (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : E n => x ∘ σ) volume volume := by
  convert! volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm using 1
  ext x i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

theorem chamber_le (n : ℕ) (S : Set (E n)) (hS : MeasurableSet S) :
    (n.factorial : ℝ≥0∞) * volume (S ∩ chamber n) ≤ ((iid n).map order) S := by
  let A (σ : Equiv.Perm (Fin n)) := (fun x : E n => x ∘ σ) ⁻¹' (S ∩ chamber n)
  have m := hS.inter (chamber_meas n)
  have pair : Pairwise (Function.onFun Disjoint A) := by
    intro σ τ h
    apply disjoint_left.mpr
    intro x hx hy
    have a : StrictMono (x ∘ σ) := hx.2.2
    have b : StrictMono (x ∘ τ) := hy.2.2
    have e := Tuple.unique_monotone a.monotone b.monotone
    apply h
    apply Equiv.ext; intro i
    apply σ.symm.injective
    apply a.injective
    simpa using congrFun e i
  have sub : (⋃ σ, A σ) ⊆ (order ⁻¹' S) ∩ cube n := by
    intro x hx
    obtain ⟨σ,h⟩ := mem_iUnion.mp hx
    have a : StrictMono (x ∘ σ) := h.2.2
    refine ⟨?_, fun i _ => ?_⟩
    · rw [mem_preimage, order, ← Tuple.comp_sort_eq_comp_iff_monotone.mpr a.monotone]
      exact h.1
    · simpa using h.2.1 (σ.symm i) (mem_univ _)
  rw [Measure.map_apply measurable_order hS, iid, Measure.restrict_apply (measurable_order hS)]
  refine le_trans (le_of_eq ?_) (measure_mono sub)
  rw [measure_iUnion pair (fun σ => (perm_pres σ).measurable m), tsum_fintype]
  have v (σ) : volume (A σ) = volume (S ∩ chamber n) :=
    (perm_pres σ).measure_preimage m.nullMeasurableSet
  simp [v, Fintype.card_perm, nsmul_eq_mul]

def path (u : E n) (i : Fin (n+1)) :=
  1 - ∑ j : Fin n, if i.val ≤ j.val then u j else 0

def points (u : E n) : E n := fun i => path u i.castSucc

theorem step (u : E n) (i : Fin n) :
    path u i.succ - path u i.castSucc = u i := by
  unfold path
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | ring1 | omega
  · simp

theorem start (u : E n) : path u 0 = weights u 0 := by simp [path, Simplex.weights]
theorem stop (u : E n) : path u (Fin.last n) = 1 := by
  simp [path, show ∀ j : Fin n, ¬ n ≤ j.val from fun j => not_le.mpr j.isLt]

theorem points_mem {u : E n} (hu : u ∈ simplex) : points u ∈ chamber n := by
  have hm : StrictMono (path u) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rw [← sub_pos, step]
    simpa [Simplex.weights] using hu i.succ
  refine ⟨fun i _ => ⟨?_, ?_⟩, hm.comp Fin.strictMono_castSucc⟩
  · exact lt_of_lt_of_le ((start u).symm ▸ hu 0 : 0 < path u 0) (hm.monotone (Fin.zero_le _))
  · exact (hm i.castSucc_lt_last).trans_eq (stop u)

theorem points_pres (n : ℕ) : MeasurePreserving (points (n := n)) volume volume := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i ≤ j then 1 else 0
  have ht : M.IsUpperTriangular := by
    intro i j h
    exact ite_eq_right (not_le.mpr h)
  have hd : M.det = 1 := by rw [Matrix.det_of_isUpperTriangular ht]; simp [M]
  have hp : MeasurePreserving (Matrix.toLin' M) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp [hd] : M.det ≠ 0)]
    simp [hd]
  convert! (volume.measurePreserving_sub_left (1 : E n)).comp hp using 1
  ext u i
  simp [points, path, Matrix.mulVec, dotProduct, M]

def right (x : E n) : E (n+1) := Fin.snoc x 1
def gaps (x : E n) : E (n+1) :=
  Fin.cons (right x 0) (fun i => right x i.succ - x i)

theorem right_points (u : E n) : right (points u) = path u := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [right, stop]
  | cast i => simp [right, points]

theorem inverse (u : E n) : gaps (points u) = weights u := by
  funext i
  cases i using Fin.cases <;> simp [gaps, right_points, start, Simplex.weights, points, step]

theorem measurable_right : Measurable (right (n := n)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.lastCases <;> simp [right]; fun_prop

theorem measurable_gaps : Measurable (gaps (n := n)) := by
  apply Measurable.of_eval
  intro i
  have hr (i : Fin (n+1)) : Measurable (fun x : E n => right x i) := (measurable_pi_apply i).comp measurable_right
  cases i using Fin.cases with
  | zero => simpa [gaps] using hr 0
  | succ i => simpa [gaps, Pi.sub_def] using (hr i.succ).sub (measurable_pi_apply i)

def spacings (x : E n) := gaps (order x)

theorem spacing_law (n : ℕ) :
    (iid n).map spacings = dirichlet (fun _ : Fin (n+1) => 1) := by
  have hp := dirichlet_prob (fun _ : Fin (n+1) => 1) (fun _ => one_pos)
  have hm : Measurable (weights (n := n)) := by
    rw [show weights (n := n) = gaps ∘ points from funext fun u => (inverse u).symm]
    exact measurable_gaps.comp (points_pres n).measurable
  unfold spacings
  change (iid n).map (gaps ∘ order) = _
  rw [← Measure.map_map measurable_gaps measurable_order]
  symm
  apply Measure.eq_of_le_of_measure_univ_eq
  · apply Measure.le_iff.mpr
    intro S hS
    rw [dirichlet_density _ (fun _ => one_pos), Measure.map_apply hm hS,
      withDensity_apply _ (hm hS), Measure.map_apply measurable_gaps hS]
    simp_rw [Fourier.Spline.uniform]
    rw [setLIntegral_const, Measure.restrict_apply (hm hS), ENNReal.ofReal_natCast]
    refine le_trans ?_ (chamber_le n _ (measurable_gaps hS))
    rw [← (points_pres n).measure_preimage
      (((measurable_gaps hS).inter (chamber_meas n)).nullMeasurableSet)]
    apply mul_le_mul_right
    apply measure_mono
    intro u hu
    exact ⟨show gaps (points u) ∈ S by rw [inverse]; exact hu.1, points_mem hu.2⟩
  · rw [Measure.map_apply measurable_gaps MeasurableSet.univ, preimage_univ,
      Measure.map_apply measurable_order MeasurableSet.univ, preimage_univ]
    simp

def model (n : ℕ) (hn : 0 < n) : Spectrum (n+1) where
  two_le := by omega
  lam := fun i => (i.val : ℝ) + 1
  pos := by intro i; positivity
  ordered := by
    intro i j h
    exact add_lt_add_left (Nat.cast_lt.mpr (show i.val < j.val from h)) _
  mult := fun _ => 2
  mult_pos := fun _ => by decide

def shifted (x : E n) := 1 + ∑ i, x i

theorem telescope (hn : 0 < n) (x : E n) :
    Z (model n hn) (gaps x) = (n:ℝ) + 1 - ∑ i, x i := by
  let f (i : Fin (n+1)) := ((i.val : ℝ)+1) * right x i
  have eq (i : Fin n) :
      (model n hn).lam i.succ * gaps x i.succ = f i.succ - f i.castSucc - x i := by
    simp [model, gaps, f, right]
    ring
  have h : f 0 + ∑ i : Fin n, f i.succ = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) :=
    (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have h0 : (model n hn).lam 0 * gaps x 0 = f 0 := by simp [model, gaps, f]
  have he : f (Fin.last n) = (n:ℝ)+1 := by simp [f, right]
  rw [Z, Fin.sum_univ_succ, h0]
  simp_rw [eq, Finset.sum_sub_distrib]
  linarith

theorem reflect (n : ℕ) :
    MeasurePreserving (fun x : E n => 1-x) (iid n) (iid n) := by
  have h : (fun x : E n => 1-x) ⁻¹' cube n = cube n := by
    ext x
    simp only [cube, mem_preimage, mem_pi, mem_univ, forall_const, Pi.sub_apply, Pi.one_apply,
      mem_Ioo]
    apply forall_congr'
    intro i
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hp := (volume.measurePreserving_sub_left (1 : E n)).restrict_preimage
    (show MeasurableSet (cube n) from MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  rw [h] at hp
  exact hp

theorem direction (hn : 0 < n) :
    (dirichlet (shape (model n hn))).map (Z (model n hn)) = (iid n).map shifted := by
  have sh : shape (model n hn) = fun _ => 1 := by ext; norm_num [shape, model]
  have h : Z (model n hn) ∘ spacings = shifted ∘ (fun x : E n => 1-x) := by
    funext x
    rw [Function.comp_apply, spacings, telescope, Function.comp_apply, shifted]
    have e : ∑ i, order x i = ∑ i, x i := Equiv.sum_comp (Tuple.sort x) x
    simp [e, Finset.sum_sub_distrib]
    ring
  rw [sh, ← spacing_law, Measure.map_map (measurable_Z _)
    (show Measurable (spacings (n := n)) from measurable_gaps.comp measurable_order), h,
    ← Measure.map_map (show Measurable (shifted (n := n)) by unfold shifted; fun_prop)
      (reflect n).measurable, (reflect n).map_eq]

/-- Density of 1 plus the sum of n independent U(0,1) draws. -/
def shiftedDensity (n : ℕ) (t : ℝ) := (((iid n).map shifted).rnDeriv volume t).toReal

theorem reference (hn : 0 < n)
    (b : OrthonormalBasis (Index (model n hn)) ℝ (Space (model n hn))) (x y : ℝ) :
    F (model n hn) b x y =
      ∫ t in Icc (1:ℝ) ((n:ℝ)+1), shiftedDensity n t *
        (chi (2*(n+1))).real (Iic (min x (y/t))) := by
  have hc : (model n hn).n = 2*(n+1) := by simp [Spectrum.n, model, Nat.mul_comm]
  have hb : Direction.band (model n hn) = Icc (1:ℝ) ((n:ℝ)+1) := by
    simp [Direction.band, Direction.lo, Direction.hi, model]
  rw [Direction.F_integral, hc, hb]
  simp only [Direction.total, direction, shiftedDensity]

end HGM.Reference.UniformSpacings
