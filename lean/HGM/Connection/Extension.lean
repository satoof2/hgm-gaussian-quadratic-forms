module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import HGM.Transport.Fundamental

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
namespace HGM.Connection
variable {a b c r t : ℝ}
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral characterization of absolute continuity with prescribed L¹ velocity.
In particular, the velocity need not be defined classically at the crossing. -/
structure Primitive (a b : ℝ) (W f : ℝ → E) : Prop where
  int : IntegrableOn f (Icc a b)
  inc : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, (∫ u in r..t, f u) = W t - W r

variable {W f : ℝ → E} {A P Q : ℝ → E →L[ℝ] E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem subint (h : IntegrableOn f (Icc a b)) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume r t := (h.mono_set (uIcc_subset_Icc hr ht)).intervalIntegrable

omit [CompleteSpace E] in
theorem Primitive.cont (h : Primitive a b W f) : ContinuousOn W (Icc a b) := by
  refine ((continuousOn_primitive h.int).add (continuousOn_const (c := W a))).congr ?_
  intro t ht
  change W t = (∫ u in Ioc a t, f u) + W a; symm
  rw [← integral_of_le ht.1, h.inc a ⟨le_rfl,ht.1.trans ht.2⟩ t ht, sub_add_cancel]

omit [CompleteSpace E] in
theorem integrable_action (cp : ContinuousOn P (Icc a b)) (hf : IntegrableOn f (Icc a b)) :
    IntegrableOn (fun t => P t (f t)) (Icc a b) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  refine (hf.norm.const_mul K).mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((cp.aestronglyMeasurable measurableSet_Icc).prodMk hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((P t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))

/-- Fubini on the triangle r < v ≤ u ≤ t, with the diagonal removed
from the second integral using atomlessness. -/
private theorem triangle (hr : r ≤ t) (hq : IntegrableOn Q (Icc r t))
    (hf : IntegrableOn f (Icc r t)) :
    (∫ u in r..t, Q u (∫ v in r..u, f v)) =
      ∫ v in r..t, (∫ u in v..t, Q u) (f v) := by
  let μ := volume.restrict (Ioc r t)
  let H := fun u v : ℝ => if v ≤ u then Q u (f v) else 0
  have h : Integrable (Function.uncurry H) (μ.prod μ) := by
    have i : Integrable (fun z : ℝ × ℝ => Q z.1 (f z.2)) (μ.prod μ) :=
      Integrable.op_fst_snd (op := fun L : E →L[ℝ] E => fun v => L v)
        (continuous_fst.clm_apply continuous_snd)
        ⟨1,fun L v => by simpa using! L.le_opNorm v⟩
        (hq.mono_set Ioc_subset_Icc_self) (hf.mono_set Ioc_subset_Icc_self)
    exact i.indicator (measurableSet_le measurable_snd measurable_fst)
  rw [integral_of_le hr, integral_of_le hr]
  refine Eq.trans ?_ ((integral_integral_swap h).trans ?_)
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change Q u (∫ v in r..u, f v) = ∫ v in Ioc r t, (Iic u).indicator (fun v => Q u (f v)) v
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hu.2,
      ← (Q u).intervalIntegral_comp_comm (subint hf ⟨le_rfl,hr⟩ (Ioc_subset_Icc_self hu)),
      integral_of_le hu.1.le]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    change (∫ u in Ioc r t, (Ici v).indicator (fun u => Q u (f v)) u) = _
    have e : Ioc r t ∩ Ici v = Icc v t := by
      ext u; simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]; constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨hv.1.trans_le h.1,h.2⟩,h.1⟩
    rw [setIntegral_indicator measurableSet_Ici,e,integral_Icc_eq_integral_Ioc,
      ContinuousLinearMap.intervalIntegral_apply (subint hq (Ioc_subset_Icc_self hv) ⟨hr,le_rfl⟩),
      integral_of_le hv.2]

theorem Primitive.action (hp : Primitive a b P Q) (cq : ContinuousOn Q (Icc a b))
    (h : Primitive a b W f) :
    Primitive a b (fun t => P t (W t)) (fun t => Q t (W t) + P t (f t)) := by
  have i := integrable_action hp.cont h.int
  have j : IntegrableOn (fun t => Q t (W t)) (Icc a b) := (cq.clm_apply h.cont).integrableOn_Icc
  have step (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (le : r ≤ t) :
      (∫ u in r..t, Q u (W u) + P u (f u)) = P t (W t) - P r (W r) := by
    have sub := Icc_subset_Icc hr.1 ht.2
    have e := triangle le (hp.int.mono_set sub) (h.int.mono_set sub)
    have l : (∫ u in r..t, Q u (∫ v in r..u, f v)) =
        ∫ u in r..t, Q u (W u) - Q u (W r) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le le] at hu
      rw [h.inc r hr u (sub hu), map_sub]
    have k : (∫ v in r..t, (∫ u in v..t, Q u) (f v)) =
        ∫ v in r..t, P t (f v) - P v (f v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le le] at hv
      rw [hp.inc v (sub hv) t ht]; rfl
    rw [l,k,intervalIntegral.integral_sub (subint j hr ht)
        (subint (cq.clm_apply continuousOn_const).integrableOn_Icc hr ht),
      ← ContinuousLinearMap.intervalIntegral_apply (subint hp.int hr ht), hp.inc r hr t ht,
      intervalIntegral.integral_sub (subint (integrable_action continuousOn_const h.int) hr ht)
        (subint i hr ht), (P t).intervalIntegral_comp_comm (subint h.int hr ht),
      h.inc r hr t ht, map_sub, sub_apply] at e
    rw [intervalIntegral.integral_add (subint j hr ht) (subint i hr ht)]
    exact by rw [sub_eq_iff_eq_add.mp e]; abel
  refine ⟨j.add i, fun r hr t ht => ?_⟩
  rcases le_total r t with le|le
  · exact step r t hr ht le
  rw [integral_symm, step t r ht hr le, neg_sub]

theorem Primitive.of_deriv (cw : ContinuousOn W (Icc a b)) (i : IntegrableOn f (Icc a b))
    (d : ∀ t ∈ Ioo a b, t ≠ 0 → HasDerivAt W (f t) t) : Primitive a b W f := by
  have step (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (le : r ≤ t)
      (nz : ∀ u ∈ Ioo r t, u ≠ 0) : (∫ u in r..t, f u) = W t - W r :=
    integral_eq_sub_of_hasDerivAt_of_le le (cw.mono (Icc_subset_Icc hr.1 ht.2))
      (fun u hu => d u ⟨hr.1.trans_lt hu.1,hu.2.trans_le ht.2⟩ (nz u hu)) (subint i hr ht)
  have inc (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (le : r ≤ t) :
      (∫ u in r..t, f u) = W t - W r := by
    by_cases h : (0:ℝ) ∈ Icc r t
    · have m := Icc_subset_Icc hr.1 ht.2 h
      rw [← integral_add_adjacent_intervals (subint i hr m) (subint i m ht),
        step r 0 hr m h.1 (fun _ hu => hu.2.ne), step 0 t m ht h.2 (fun _ hu => hu.1.ne')]
      abel
    exact step r t hr ht le (fun _ hu e => h (e ▸ Ioo_subset_Icc_self hu))
  refine ⟨i, fun r hr t ht => ?_⟩
  rcases le_total r t with le|le
  · exact inc r t hr ht le
  rw [integral_symm, inc t r ht hr le, neg_sub]

structure Frame (a b c : ℝ) (A P Q : ℝ → E →L[ℝ] E) : Prop where
  cont : ContinuousOn A (Icc a b)
  init : P c = 1
  inv : ∀ t ∈ Icc a b, Q t * P t = 1
  rev : ∀ t ∈ Icc a b, P t * Q t = 1
  fwd : ∀ t ∈ Icc a b, HasDerivWithinAt P (A t * P t) (Icc a b) t
  back : ∀ t ∈ Icc a b, HasDerivWithinAt Q (-(Q t * A t)) (Icc a b) t

theorem frame_exists [FiniteDimensional ℝ E] (ca : ContinuousOn A (Icc a b)) (hc : c ∈ Icc a b) :
    ∃ P Q, Frame a b c A P Q := by
  let L := ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
  obtain ⟨P,e,d,_⟩ := Transport.solve (L.continuous.comp_continuousOn ca) hc 1
  obtain ⟨Q,l,k,_⟩ := Transport.solve (L.flip.continuous.comp_continuousOn ca).neg hc 1
  have inv : ∀ t ∈ Icc a b, Q t * P t = 1 := by
    let Z : ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun _ => 0
    have D : Transport.Solves Z (Icc a b) (fun t => Q t * P t) := by
      intro t ht
      have h := (k t ht).mul (d t ht)
      change HasDerivWithinAt _ (-(Q t * A t) * P t + Q t * (A t * P t)) _ _ at h
      rw [neg_mul,mul_assoc,neg_add_cancel] at h
      exact h
    exact fun _ ht => Transport.unique continuousOn_const hc D (g := fun _ => 1)
      (fun t _ => hasDerivWithinAt_const _ _ _) (by simp [l,e]) ht
  refine ⟨P,Q,ca,e,inv,fun t ht => ?_,d,k⟩
  have i : (Q t).toLinearMap * (P t).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap (inv t ht)
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.mp i)

omit [CompleteSpace E] in
theorem Frame.cp (h : Frame a b c A P Q) : ContinuousOn P (Icc a b) :=
  fun _ ht => (h.fwd _ ht).continuousWithinAt
omit [CompleteSpace E] in
theorem Frame.cq (h : Frame a b c A P Q) : ContinuousOn Q (Icc a b) :=
  fun _ ht => (h.back _ ht).continuousWithinAt

omit [CompleteSpace E] in
theorem Primitive.congr (h : Primitive a b W f) {g : ℝ → E}
    (e : ∀ᵐ t : ℝ, t ∈ Icc a b → f t = g t) : Primitive a b W g := by
  refine ⟨h.int.congr (ae_restrict_iff' measurableSet_Icc |>.mpr e), fun r hr t ht => ?_⟩
  rw [← h.inc r hr t ht]
  exact intervalIntegral.integral_congr_ae (e.mono fun u hu m =>
    (hu (uIcc_subset_Icc hr ht (Ioc_subset_Icc_self m))).symm)

def Solution (a b : ℝ) (A : ℝ → E →L[ℝ] E) (f W : ℝ → E) :=
  Primitive a b W (fun t => A t (W t) + f t)

def extend (c : ℝ) (P Q : ℝ → E →L[ℝ] E) (f : ℝ → E) (v : E) (t : ℝ) :=
  P t (v + ∫ u in c..t, Q u (f u))

theorem extend_solves (h : Frame a b c A P Q) (hc : c ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b)) (v : E) :
    extend c P Q f v c = v ∧ Solution a b A f (extend c P Q f v) := by
  have i := integrable_action h.cq hf
  have V : Primitive a b (fun t => v + ∫ u in c..t, Q u (f u)) (fun t => Q t (f t)) := by
    refine ⟨i,fun r hr t ht => ?_⟩
    rw [add_sub_add_left_eq_sub, integral_interval_sub_left (subint i hc ht) (subint i hc hr)]
  have cp := h.cont.mul h.cp
  have p : Primitive a b P (fun t => A t * P t) := Primitive.of_deriv h.cp
    cp.integrableOn_Icc (fun t ht _ => (h.fwd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
  refine ⟨by simp [extend,h.init], (p.action cp V).congr (Eventually.of_forall fun t ht => ?_)⟩
  rw [← mul_apply_eq_comp, h.rev t ht]
  rfl

theorem representation (h : Frame a b c A P Q) (hc : c ∈ Icc a b)
    (hw : Solution a b A f W) : EqOn W (extend c P Q f (W c)) (Icc a b) := by
  have cq := (h.cq.mul h.cont).neg
  have q : Primitive a b Q (fun t => -(Q t * A t)) := Primitive.of_deriv h.cq
    cq.integrableOn_Icc (fun t ht _ => (h.back t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
  have V : Primitive a b (fun t => Q t (W t)) (fun t => Q t (f t)) := by
    refine (q.action cq hw).congr (Eventually.of_forall fun t _ => ?_)
    simp [map_add]
  have q0 := h.inv c hc
  rw [h.init,mul_one] at q0
  intro t ht
  unfold extend
  rw [V.inc c hc t ht, q0, one_apply_eq_self, add_sub_cancel,
    ← mul_apply_eq_comp, h.rev t ht, one_apply_eq_self]

theorem solution_unique (h : Frame a b c A P Q) (hc : c ∈ Icc a b)
    {Z : ℝ → E} (hw : Solution a b A f W) (hz : Solution a b A f Z)
    (e : W c = Z c) : EqOn W Z (Icc a b) := by
  have r := representation h hc hw
  rw [e] at r
  exact r.trans (representation h hc hz).symm

omit [CompleteSpace E] in
theorem extend_point {g : ℝ → E} (d : ℝ) (e : ∀ t, t ≠ d → f t = g t) (v : E) :
    extend c P Q f v = extend c P Q g v := by
  funext t
  unfold extend
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [show ∀ᵐ u : ℝ, u ≠ d by simp [ae_iff] ] with u hu
  rw [e _ hu]
  exact fun _ => rfl

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A single normalized frame works for all L¹ inputs and all initial states.
The initial point can lie on either side, including either endpoint. -/
theorem connection [FiniteDimensional ℝ E] (ca : ContinuousOn A (Icc a b))
    (hc : c ∈ Icc a b) (D : U →L[ℝ] E) :
    ∃ P Q, Frame a b c A P Q ∧
      ∀ M : ℝ → U, IntegrableOn M (Icc a b) → ∀ v : E,
        let Y := extend c P Q (fun t => D (M t)) v
        Y c = v ∧ Solution a b A (fun t => D (M t)) Y ∧
        ∀ Z, Z c = v → Solution a b A (fun t => D (M t)) Z → EqOn Z Y (Icc a b) := by
  obtain ⟨P,Q,h⟩ := frame_exists ca hc
  refine ⟨P,Q,h,fun M hm v => ?_⟩
  obtain ⟨e,d⟩ := extend_solves h hc (D.integrable_comp hm) v
  exact ⟨e,d,fun _ ez dz => solution_unique h hc dz d (ez.trans e.symm)⟩

omit [CompleteSpace E] in
theorem point_independent {M N : ℝ → U} (D : U →L[ℝ] E) (e : ∀ t, t ≠ 0 → M t = N t)
    (v : E) :
    extend c P Q (fun t => D (M t)) v = extend c P Q (fun t => D (N t)) v :=
  extend_point 0 (fun t ht => congrArg D (e t ht)) v

omit [CompleteSpace E] in
/-- The ε–δ criterion for arbitrary finite families of nonoverlapping intervals. -/
theorem Primitive.absolute (h : Primitive a b W f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (l r : Fin n → ℝ),
      (∀ i, l i ∈ Icc a b ∧ r i ∈ Icc a b ∧ l i ≤ r i) →
      Pairwise (fun i j => Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j))) →
      (∑ i, (r i - l i)) < δ → (∑ i, ‖W (r i) - W (l i)‖) < ε := by
  obtain ⟨δ,hd,small⟩ := (memLp_one_iff_integrable.mpr h.int).eLpNorm_indicator_le
    le_rfl ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (half_pos he))
  obtain ⟨η,_,hη,hηδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  refine ⟨η,by simpa using! hη,fun n l r m dis len => ?_⟩
  let J := fun i => Ioc (l i) (r i)
  let U := ⋃ i ∈ Finset.univ, J i
  have sub (i) : J i ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (m i).1.1 (m i).2.1.2)
  have su : U ⊆ Icc a b := iUnion₂_subset fun i _ => sub i
  have mu : MeasurableSet U := MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
    measurableSet_Ioc
  have bound : volume U ≤ ENNReal.ofReal η := by
    refine (measure_biUnion_finset_le Finset.univ J).trans ?_
    simp only [J,Real.volume_Ioc]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (m i).2.2)]
    exact ENNReal.ofReal_le_ofReal len.le
  have e := small U mu.nullMeasurableSet (((Measure.restrict_le_self (μ := volume) (s := Icc a b) U).trans bound).trans hηδ.le)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict mu.nullMeasurableSet, Measure.restrict_restrict_of_subset su,
    eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm
      (h.int.mono_set su)] at e
  rotate_left
  · exact (h.int.mono_set su).aestronglyMeasurable
  have ee := (ENNReal.ofReal_le_ofReal_iff (half_pos he).le).mp e
  refine lt_of_le_of_lt ?_ (ee.trans_lt (half_lt_self he))
  unfold U
  rw [integral_biUnion_finset (s := J) Finset.univ (fun _ _ => measurableSet_Ioc)
    (fun i _ j _ ne => dis ne) (fun i _ => (h.int.mono_set (sub i)).norm)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← h.inc _ (m i).1 _ (m i).2.1, intervalIntegral.integral_of_le (m i).2.2]
  exact norm_integral_le_integral_norm _

end General
end HGM.Connection
