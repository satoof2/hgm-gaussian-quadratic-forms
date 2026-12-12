module
public import Mathlib.Topology.Algebra.Order.Floor

public import HGM.P1.Setup
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Filter Function Set intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Nat Interval Topology

namespace HGM.Transport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b c : ℝ} {A : ℝ → E →L[ℝ] E}

def Solves (A : ℝ → E →L[ℝ] E) (S : Set ℝ) (f : ℝ → E) :=
  ∀ t ∈ S, HasDerivWithinAt f (A t (f t)) S t

/-- Global Picard iteration. The factorial estimate follows Mathlib's
PicardLindelof.FunSpace, on all continuous curves since the field is linear. -/
theorem solve (hA : ContinuousOn A (Icc a b)) (hc : c ∈ Icc a b) (v : E) :
    ∃ f, f c = v ∧ Solves A (Icc a b) f ∧
      ∀ g, g c = v → Solves A (Icc a b) g → EqOn g f (Icc a b) := by
  let P := projIcc a b (hc.1.trans hc.2)
  have cp : Continuous P := continuous_projIcc
  have pe : ∀ t ∈ Icc a b, (P t : ℝ) = t := fun t ht => by
    unfold P; rw [projIcc_of_mem _ ht]
  let F := fun (f : C(Icc a b, E)) (t : ℝ) => A (P t) (f (P t))
  have cf : ∀ f, Continuous (F f) := fun f =>
    (hA.domRestrict.comp cp).clm_apply (f.continuous.comp cp)
  have hi := fun f => (cf f).intervalIntegrable (μ := volume)
  let J : C(Icc a b, E) → C(Icc a b, E) := fun f =>
    ⟨fun t => v + ∫ r in c..(t : ℝ), F f r,
      continuous_const.add ((continuous_primitive (hi f) c).comp continuous_subtype_val)⟩
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hl := (norm_nonneg _).trans (hL c hc)
  have estimate (f g : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
      dist (J^[n] f t) (J^[n] g t) ≤ (L * |t.val - c|)^n / n ! * dist f g := by
    induction n generalizing t with
    | zero => simpa using (ContinuousMap.dist_apply_le_dist (f := f) (g := g) t)
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      change dist (v + ∫ r in c..(t : ℝ), F (J^[n] f) r)
        (v + ∫ r in c..(t : ℝ), F (J^[n] g) r) ≤ _
      rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hi _ _ _) (hi _ _ _),
        norm_integral_eq_norm_integral_uIoc]
      refine le_trans (b := ∫ r in Ι c (t : ℝ), L * ((L * |r-c|)^n / n ! * dist f g)) ?_ ?_
      · refine norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop)) ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
        unfold F
        rw [← map_sub]
        refine ((A (P r)).le_opNorm _).trans (mul_le_mul (hL _ (P r).2) ?_ (norm_nonneg _) hl)
        rw [← dist_eq_norm]
        exact (ih (P r)).trans_eq (by rw [pe r (uIcc_subset_Icc hc t.2 (Ioc_subset_Icc_self hr))])
      · apply le_of_eq
        simp_rw [mul_pow, div_eq_mul_inv, mul_assoc, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_mul_const, integral_pow_abs_sub_uIoc, div_eq_mul_inv,
          pow_succ' L, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_assoc]
  have hab := sub_nonneg.mpr (hc.1.trans hc.2)
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (L * (b-a))).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hpos : 0 ≤ (L * (b-a))^n / n ! := by positivity
  have hj : ContractingWith ⟨_, hpos⟩ J^[n] := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun f g =>
      (ContinuousMap.dist_le (mul_nonneg hpos dist_nonneg)).mpr fun t => (estimate f g n t).trans ?_⟩
    have ht : |t.val - c| ≤ b-a := abs_le.mpr (by
      have := t.property
      constructor <;> linarith [this.1, this.2, hc.1, hc.2])
    gcongr
  let f := ContractingWith.fixedPoint _ hj
  have hf : IsFixedPt J f := hj.isFixedPt_fixedPoint_iterate
  have eq (t : ℝ) (ht : t ∈ Icc a b) : f (P t) = v + ∫ r in c..t, F f r := by
    have h := congrArg (fun u : C(Icc a b, E) => u (P t)) hf.eq.symm
    change f (P t) = v + ∫ r in c..(P t : ℝ), F f r at h
    rwa [pe t ht] at h
  refine ⟨fun t => f (P t), by simp [eq c hc], ?_, ?_⟩
  · intro t ht
    have d := integral_hasDerivAt_right (hi f c t) ((cf f).stronglyMeasurableAtFilter _ _)
      (cf f).continuousAt
    have hFt : F f t = A t (f (P t)) := by simp only [F, pe t ht]
    rw [hFt] at d
    exact (d.const_add v).hasDerivWithinAt.congr (fun r hr => eq r hr) (eq t ht)
  · intro g hg dg
    let G : C(Icc a b, E) := ⟨_, (show ContinuousOn g (Icc a b) from
      fun t ht => (dg t ht).continuousWithinAt).domRestrict⟩
    have fixG : IsFixedPt J G := by
      ext t
      change v + (∫ r in c..(t : ℝ), F G r) = g t
      have sub := uIcc_subset_Icc hc t.2
      rw [integral_eq_sub_of_hasDeriv_right (f := g)
        (fun r hr => ((dg r (sub hr)).continuousWithinAt.mono sub)) ?_ (hi G _ _), ← hg]
      · abel
      · intro r hr
        have hr' := sub (Ioo_subset_Icc_self hr)
        have e : F G r = A r (g r) := by simp [F, G, pe r hr']
        rw [e]
        exact ((dg r hr').hasDerivAt (mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)).hasDerivWithinAt
    have he := hj.fixedPoint_unique' (fixG.iterate n) (hf.iterate n)
    intro t ht
    change g t = f (P t)
    rw [← he]
    simp [G, pe t ht]

theorem unique (hA : ContinuousOn A (Icc a b)) (hc : c ∈ Icc a b)
    {f g} (df : Solves A (Icc a b) f) (dg : Solves A (Icc a b) g) (e : f c = g c) :
    EqOn f g (Icc a b) := by
  obtain ⟨_, _, _, u⟩ := solve hA hc (g c)
  exact (u f e df).trans (u g rfl dg).symm

open P1
variable {k : ℕ} {M : ℝ → Mat k}

def left (M : ℝ → Mat k) (t : ℝ) := ContinuousLinearMap.mul ℝ (Mat k) (M t)

theorem left_cont {S : Set ℝ} (h : ContinuousOn M S) : ContinuousOn (left M) S :=
  (ContinuousLinearMap.mul ℝ (Mat k)).continuous.comp_continuousOn h

theorem fundamental (h : ContinuousOn M (Icc a b)) (hc : c ∈ Icc a b) :
    ∃ Φ, Φ c = 1 ∧ Solves (left M) (Icc a b) Φ ∧ ∀ t ∈ Icc a b, IsUnit (Φ t) := by
  obtain ⟨Φ, e, d, _⟩ := solve (left_cont h) hc 1
  let R := (ContinuousLinearMap.mul ℝ (Mat k)).flip
  obtain ⟨Ψ, e', d', _⟩ := solve (R.continuous.comp_continuousOn h).neg hc 1
  refine ⟨Φ, e, d, fun t ht => ?_⟩
  let Z : ℝ → Mat k →L[ℝ] Mat k := fun _ => 0
  have prod : Solves Z (Icc a b) (fun r => Ψ r * Φ r) := by
    intro r hr
    have D := (d' r hr).mul (d r hr)
    change HasDerivWithinAt _ (-(Ψ r * M r) * Φ r + Ψ r * (M r * Φ r)) _ _ at D
    rw [neg_mul, mul_assoc, neg_add_cancel] at D
    exact D
  have one : Solves Z (Icc a b) (fun _ => 1) :=
    fun r _ => hasDerivWithinAt_const _ _ _
  have inv : Ψ t * Φ t = 1 :=
    unique continuousOn_const hc prod one (by simp [e, e']) ht
  exact ⟨⟨Φ t, Ψ t, mul_eq_one_comm.mp inv, inv⟩, rfl⟩

variable {s : Spectrum k} (p : Ray s)

theorem continuous_B : ContinuousOn (B p) (time p) :=
  continuousOn_const.sub (((continuousOn_const.sub continuousOn_id).inv₀
    (fun _ ht => (x_pos p ht).ne')).smul continuousOn_const)

private theorem sub_time {T : ℝ} (h : T < p.x₀) : Icc 0 T ⊆ time p :=
  fun _ ht => ⟨ht.1, ht.2.trans_lt h⟩

theorem reverse : ∃ Φ, IsPropagator p Φ ∧ ∀ t ∈ time p, IsUnit (Φ t) := by
  classical
  have localSol (T : time p) := fundamental ((continuous_B p).mono (sub_time p T.property.2))
    (show (0 : ℝ) ∈ Icc 0 T.val from ⟨le_rfl, T.property.1⟩)
  choose F e d inv using localSol
  have extend (t : time p) : ∃ T : time p, t.val < T.val := by
    obtain ⟨u, hu, hu'⟩ := exists_between t.property.2
    exact ⟨⟨u, t.property.1.trans hu.le, hu'⟩, hu⟩
  choose U hu using extend
  let Φ := fun t => if h : t ∈ time p then F (U ⟨t,h⟩) t else 0
  have agree (T : time p) (t : ℝ) (ht : t ∈ Icc 0 T.val) : Φ t = F T t := by
    have m := sub_time p T.property.2 ht
    let V := U ⟨t,m⟩
    have r (W : time p) (hw : t ≤ W.val) : Solves (left (B p)) (Icc 0 t) (F W) :=
      fun q hq => (d W q (Icc_subset_Icc_right hw hq)).mono (Icc_subset_Icc_right hw)
    unfold Φ
    rw [dite_eq_left m]
    exact unique (left_cont ((continuous_B p).mono (sub_time p m.2)))
      (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.1⟩)
      (r V (hu ⟨t,m⟩).le) (r T ht.2) ((e V).trans (e T).symm) ⟨ht.1, le_rfl⟩
  refine ⟨Φ, ⟨by simp [Φ, zero_mem, e], ?_⟩, ?_⟩
  · intro t ht
    let T := U ⟨t,ht⟩
    have lt : t < T.val := hu ⟨t,ht⟩
    have m : t ∈ Icc 0 T.val := ⟨ht.1, lt.le⟩
    rw [agree T t m]
    have D := (d T t m).mono_of_mem_nhdsWithin (s := time p) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)]
        with q hq hq' using ⟨hq.1, le_of_lt hq'⟩)
    refine D.congr_of_eventuallyEq ?_ (agree T t m)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)]
      with q hq hq' using agree T q ⟨hq.1, le_of_lt hq'⟩
  · intro t ht
    simp only [Φ, dite_eq_left ht]
    exact inv _ _ ⟨ht.1, (hu ⟨t,ht⟩).le⟩

private def action : Mat k →L[ℝ] (Vec k →L[ℝ] Vec k) :=
  LinearMap.toContinuousLinearMap {
    toFun := op
    map_add' := by intros; simp [op]
    map_smul' := by intros; simp [op] }

/-- A fundamental matrix acts on arbitrary initial vectors. -/
theorem apply_solution {S : Set ℝ} {Φ : ℝ → Mat k}
    (d : Solves (left M) S Φ) (v : Vec k) :
    Solves (fun t => op (M t)) S (fun t => op (Φ t) v) := by
  intro t ht
  have D := (action.hasFDerivAt.comp_hasDerivWithinAt t (d t ht)).clm_apply
    (hasDerivWithinAt_const t S v)
  change HasDerivWithinAt (fun r => op (Φ r) v)
    (op (M t * Φ t) v + op (Φ t) 0) S t at D
  simpa only [op, map_zero, add_zero, map_mul, mul_apply_eq_comp] using D

theorem propagates_on {Φ : ℝ → Mat k} (h : IsPropagator p Φ)
    {U : ℝ → Vec k} {T : ℝ} (hT : T ∈ time p)
    (d : Solves (fun t => op (B p t)) (Icc 0 T) (fun t => U (x p t))) :
    ∀ t ∈ Icc 0 T, U (x p t) = op (Φ t) (U p.x₀) := by
  have sub := sub_time p hT.2
  have D : Solves (left (B p)) (Icc 0 T) Φ :=
    fun t ht => (h.ode t (sub ht)).mono sub
  have cont : ContinuousOn (fun t => op (B p t)) (Icc 0 T) :=
    action.continuous.comp_continuousOn ((continuous_B p).mono sub)
  intro t ht
  exact unique cont (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.1⟩) d
    (apply_solution D (U p.x₀)) (by simp [x, h.initial, op]) ht

theorem propagates {Φ : ℝ → Mat k} (h : IsPropagator p Φ)
    {U : ℝ → Vec k} (d : IsSolution p (fun t => U (x p t))) : Propagates p Φ U := by
  intro t ht
  exact propagates_on p h ht (fun r hr =>
    (d r (sub_time p ht.2 hr)).mono (sub_time p ht.2)) t ⟨ht.1, le_rfl⟩

end HGM.Transport
