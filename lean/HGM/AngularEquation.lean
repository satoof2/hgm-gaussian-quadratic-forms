module
public import HGM.Transport.GeneralRegularity
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
namespace HGM.Normal

variable {k : ℕ} {s : Spectrum k} {d : Gap k}
  (b : OrthonormalBasis (Index s) ℝ (Space s))

def angles (s : Spectrum k) (d : Gap k) := Ioo (s.lam d.left) (s.lam d.right)

def angularRhs (s : Spectrum k) (i : Fin k) (t : ℝ) :=
  (s.mult i / 2 * (∑ j, deriv (cumulative s j) t) -
    ((s.n : ℝ) / 2 - 1) * deriv (cumulative s i) t) / (s.lam i - t)

theorem unit_region {t : ℝ} (ht : t ∈ angles s d) : (1,t) ∈ region s d :=
  ⟨one_pos, by simpa using ht.1, by simpa using ht.2⟩

theorem unit_M (i : Fin k) {t : ℝ} (ht : t ∈ angles s d) :
    (moments s b).M i 1 t = ChiSq.density s.n 1 * deriv (cumulative s i) t := by
  rw [M_eq b (unit_region ht), smoothM, div_one]

theorem unit_density_ne (s : Spectrum k) : ChiSq.density s.n 1 ≠ 0 := by
  have hn : (0:ℝ) < s.n := by exact_mod_cast n_pos s
  exact (ProbabilityTheory.gammaPDFReal_pos (by positivity) (by norm_num) one_pos).ne'

include b in
theorem equation4 (i : Fin k) {t : ℝ} (ht : t ∈ angles s d) :
    HasDerivAt (deriv (cumulative s i)) (angularRhs s i t) t := by
  have p := unit_region ht
  have hn (j) : s.lam j - t ≠ 0 := by simpa [z] using lam_sub_z_ne_zero p j
  have hd := (cumulative_twice s b hn i).hasDerivAt
  have h := ((partials b p).My i).unique
    ((hd.const_mul (ChiSq.density s.n 1)).congr_of_eventuallyEq
      (show (moments s b).M i 1 =ᶠ[𝓝 t] _ from
        (isOpen_Ioo.eventually_mem ht).mono fun _ hu => unit_M b i (d := d) hu))
  rw [M_y p (transport_of_ibp p (partials_on b d) (ibp_on b d) (mixedT b p))
    (scaling b p), (weights p (partials_on b d)).f] at h
  simp only [unit_M b _ ht, ← Finset.mul_sum, div_one, z, Spectrum.h] at h
  rw [← show deriv (deriv (cumulative s i)) t = angularRhs s i t by
    apply mul_left_cancel₀ (unit_density_ne s)
    rw [← h, angularRhs]
    ring]
  exact hd

include b in
theorem angular_regular (i : Fin k) :
    LocallyIntegrableOn (angularRhs s i) (angles s d) volume ∧
    ∀ u v, uIcc u v ⊆ angles s d → AbsolutelyContinuousOnInterval (deriv (cumulative s i)) u v := by
  have hc (j) : ContinuousOn (deriv (cumulative s j)) (angles s d) :=
    fun _ ht => (equation4 b j ht).continuousAt.continuousWithinAt
  have hr : ContinuousOn (angularRhs s i) (angles s d) := by
    unfold angularRhs
    refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) ?_
    · fun_prop
    · intro t ht
      simpa [z] using lam_sub_z_ne_zero (unit_region ht) i
  refine ⟨hr.locallyIntegrableOn measurableSet_Ioo, fun u v huv => ?_⟩
  apply ContDiffOn.absolutelyContinuousOnInterval
  apply ContDiffOn.mono _ huv
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen (angles s d) from isOpen_Ioo)]
  exact ⟨fun _ h => (equation4 b i h).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr (hr.congr fun _ h => (equation4 b i h).deriv)⟩

end HGM.Normal
