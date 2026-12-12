module
public import HGM.AngularEquation
public import HGM.Closure
public import HGM.AnalyticSystem

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace HGM.Normal
open Transport.Path
set_option maxHeartbeats 250000

private theorem analytic_sum {n : ℕ} {f : Fin n → Pt → ℝ} {p : Pt}
    (h : ∀ i, AnalyticAt ℝ (f i) p) : AnalyticAt ℝ (fun q => ∑ i, f i q) p := by
  simpa only [← Finset.sum_apply] using
    (Finset.univ.analyticAt_sum (f := f) (fun i _ => h i))

private theorem analytic_rat {D : Set Pt} {f : Field2} {p : Pt}
    (h : RationalOn D f) (hp : p ∈ D) : AnalyticAt ℝ (Function.uncurry f) p := by
  induction h with
  | const => exact analyticAt_const
  | X => exact analyticAt_fst
  | Y => exact analyticAt_snd
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ ne a b => exact a.div b (ne hp)
  | sum _ ih => exact analytic_sum ih

variable {r : ℕ} {s : Spectrum (r+1)} {g : Gap (r+1)} {p : Pt}

theorem analytic_coeff (a : Axis) (hp : p ∈ region s g) :
    AnalyticAt ℝ (coeff s a) p := by
  let L : (ReducedIndex (r+1) → Reduced (r+1)) →L[ℝ] Flat.Mat r :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h : AnalyticAt ℝ (fun q : Pt => fun i j => systemMatrix q.1 q.2 s a i j) p :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
      analytic_rat (matrix_rational s g a i j) hp
  exact (L.analyticAt _).comp h

def assembleAxis (l : Pt →L[ℝ] ℝ) :
    Flat.Mat r →L[ℝ] Transport.Path.Vec r →L[ℝ] Pt →L[ℝ] Transport.Path.Vec r :=
  (ContinuousLinearMap.compL ℝ (Transport.Path.Vec r) (Transport.Path.Vec r) (Pt →L[ℝ] Transport.Path.Vec r)
    (ContinuousLinearMap.smulRightL ℝ Pt (Transport.Path.Vec r) l)).comp act

def normalCoeff (s : Spectrum (r+1)) (p : Pt) : Transport.Path.Vec r →L[ℝ] Pt →L[ℝ] Transport.Path.Vec r :=
  assembleAxis (ContinuousLinearMap.fst ℝ ℝ ℝ) (coeff s .x p) +
  assembleAxis (ContinuousLinearMap.snd ℝ ℝ ℝ) (coeff s .y p)

private theorem analytic_post {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Pt → E}
    (h : AnalyticAt ℝ f p) : AnalyticAt ℝ (L ∘ f) p :=
  (L.analyticAt (f p)).comp h

theorem analytic_normalCoeff (hp : p ∈ region s g) : AnalyticAt ℝ (normalCoeff s) p := by
  let X := assembleAxis (r := r) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Y := assembleAxis (r := r) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hx := analytic_post
    (E := Flat.Mat r) (F := Transport.Path.Vec r →L[ℝ] Pt →L[ℝ] Transport.Path.Vec r)
    X (analytic_coeff .x hp)
  have hy := analytic_post
    (E := Flat.Mat r) (F := Transport.Path.Vec r →L[ℝ] Pt →L[ℝ] Transport.Path.Vec r)
    Y (analytic_coeff .y hp)
  exact hx.add hy

variable (b : OrthonormalBasis (Index s) ℝ (Space s))

def normalU (p : Pt) := reduce ((moments s b).state p.1 p.2)

theorem normalU_hasFDerivAt (hp : p ∈ region s g) :
    HasFDerivAt (normalU b) (normalCoeff s p (normalU b p)) p := by
  let W := fun x y => reduce ((moments s b).state x y)
  have sys : ∀ x y, (x,y) ∈ region s g → ReducedSystem s x y W :=
    fun _ _ h => normal_reduced b h
  have hd : DifferentiableAt ℝ (normalU b) p :=
    differentiableAt_pi.mpr fun i => Transport.reduced_differentiable sys hp i
  let D := fderiv ℝ (normalU b) p
  have dx : HasDerivAt (fun x => (x,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have dy : HasDerivAt (fun y => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hx : D (1,0) = act (coeff s .x p) (normalU b p) :=
    (hd.hasFDerivAt.comp_hasDerivAt (l := normalU b) p.1 dx).unique (hasDerivAt_pi.mpr (fun i => sys _ _ hp .x i))
  have hy : D (0,1) = act (coeff s .y p) (normalU b p) :=
    (hd.hasFDerivAt.comp_hasDerivAt (l := normalU b) p.2 dy).unique (hasDerivAt_pi.mpr (fun i => sys _ _ hp .y i))
  have eq : D = normalCoeff s p (normalU b p) := by
    apply ContinuousLinearMap.ext
    intro q
    change D q = q.1 • act (coeff s .x p) (normalU b p) +
      q.2 • act (coeff s .y p) (normalU b p)
    rw [← hx, ← hy, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [← eq]
  exact hd.hasFDerivAt

theorem analytic_M_of_U (hp : p ∈ region s g) (hu : AnalyticAt ℝ (normalU b) p)
    (i : Fin (r+1)) :
    AnalyticAt ℝ (fun q : Pt => (moments s b).M i q.1 q.2) p := by
  have hm (j : Fin r) :
      AnalyticAt ℝ (fun q : Pt => (moments s b).M j.castSucc q.1 q.2) p :=
    analyticAt_pi_iff.mp hu (.M j)
  induction i using Fin.lastCases with
  | cast j => exact hm j
  | last =>
    have hz : AnalyticAt ℝ (fun q : Pt => z q.1 q.2) p :=
      analyticAt_snd.div analyticAt_fst (x_ne_zero hp)
    have hl (j : Fin (r+1)) : AnalyticAt ℝ (fun q : Pt => s.lam j - z q.1 q.2) p :=
      analyticAt_const.sub hz
    have hr : AnalyticAt ℝ (fun q : Pt =>
        recoverLast s q.1 q.2 (fun j => (moments s b).M j.castSucc q.1 q.2)) p :=
      (analytic_sum (fun j : Fin r => (hl j.castSucc).mul (hm j))).neg.div
        (hl (Fin.last r)) (lam_sub_z_ne_zero hp _)
    apply hr.congr
    filter_upwards [(region_open s g).eventually_mem hp] with q hq
    exact ((residual_zero_iff hq (fun j => (moments s b).M j q.1 q.2)).mp
      (weights hq (partials_on b g)).constraint).symm

theorem analytic_angular_of_U {t : ℝ} (ht : t ∈ angles s g)
    (hu : AnalyticAt ℝ (normalU b) (1,t)) (i : Fin (r+1)) :
    AnalyticAt ℝ (deriv (cumulative s i)) t := by
  have line : AnalyticAt ℝ (fun u : ℝ => ((1 : ℝ),u)) t :=
    analyticAt_const.prod analyticAt_id
  have h : AnalyticAt ℝ (fun u => (moments s b).M i 1 u) t :=
    (analytic_M_of_U b (unit_region ht) hu i).comp line
  apply (h.div_const (c := ChiSq.density s.n 1)).congr
  filter_upwards [isOpen_Ioo.eventually_mem ht] with u hu'
  exact (div_eq_iff (unit_density_ne s)).mpr ((unit_M b i hu').trans (mul_comm _ _))

/-- The reduced Gaussian state is jointly real analytic inside each sector. -/
theorem analytic_U (hp : p ∈ region s g) : AnalyticAt ℝ (normalU b) p :=
  AnalyticSystem.analyticAt (A := normalCoeff s) (analytic_normalCoeff hp)
    (((region_open s g).eventually_mem hp).mono fun _ hq => normalU_hasFDerivAt b hq)

theorem analytic_M (hp : p ∈ region s g) (i : Fin (r+1)) :
    AnalyticAt ℝ (fun q : Pt => (moments s b).M i q.1 q.2) p :=
  analytic_M_of_U b hp (analytic_U b hp) i

include b in
/-- This is the derivative representative, with no choice of density version. -/
theorem analytic_angular {t : ℝ} (ht : t ∈ angles s g) (i : Fin (r+1)) :
    AnalyticAt ℝ (deriv (cumulative s i)) t :=
  analytic_angular_of_U b ht (analytic_U b (unit_region ht)) i

end HGM.Normal
