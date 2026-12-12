module
public import HGM.Direction.Identities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section
noncomputable section
namespace HGM.Reference.SevenDirect
open MeasureTheory Set Real intervalIntegral
set_option maxHeartbeats 1000000

def d (s v : ℝ) := 3+(s-3)*v^2
def clip (r : ℝ) := √(min 1 (max 0 r))
def cut (s z : ℝ) := clip ((z-3)/(s-3))
def lo (s z : ℝ) := if 3 < s then cut s z else 0
def hi (s z : ℝ) := if s < 3 then cut s z else if s = 3 ∧ 3 ≤ z then 0 else 1

variable {s z v a b : ℝ}

theorem positive (hs : 0 < s) (hv : v ∈ Icc (0:ℝ) 1) : 0 < d s v := by
  have h : v^2 ≤ 1 := by nlinarith [hv.1,hv.2]
  unfold d
  rcases le_total s 3 with h'|h'
  · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg v)]

theorem bounds (s z : ℝ) : 0 ≤ lo s z ∧ lo s z ≤ hi s z ∧ hi s z ≤ 1 := by
  have h : cut s z ≤ 1 := by
    rw [cut, clip, sqrt_le_iff]
    exact ⟨by norm_num, by simp⟩
  have p : 0 ≤ cut s z := sqrt_nonneg _
  unfold lo hi
  split_ifs <;> constructor <;> first | linarith | constructor <;> linarith

theorem window (s z : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    z < d s v ↔ lo s z < v ∧ v < hi s z := by
  have p := hv.1
  have q := hv.2
  have h : v^2 < 1 := by nlinarith
  have h' : 0 < v^2 := by positivity
  unfold lo hi d cut clip
  rcases lt_trichotomy s 3 with l|rfl|r
  · rw [ite_eq_right (not_lt.mpr l.le), ite_eq_left l, and_iff_right p,
      lt_sqrt p.le, lt_min_iff, and_iff_right h, lt_max_iff,
      or_iff_right (not_lt.mpr h'.le), lt_div_iff_of_neg (by linarith : s-3 < 0)]
    constructor <;> intro <;> linarith
  · by_cases hz : 3 ≤ z <;> simp [hz, p, q, not_lt.mpr p.le]; linarith
  · rw [ite_eq_left r, ite_eq_right (not_lt.mpr r.le),
      ite_eq_right (by simp [ne_of_gt r] : ¬(s = 3 ∧ 3 ≤ z)), and_iff_left q,
      sqrt_lt' p, min_lt_iff, or_iff_right (not_lt.mpr h.le),
      max_lt_iff, and_iff_right h', div_lt_iff₀ (by linarith : 0 < s-3)]
    constructor <;> intro <;> linarith

theorem clipped {r : ℝ} : (r ≤ 0 → clip r = 0) ∧ (1 ≤ r → clip r = 1) := by
  constructor
  · intro h; simp [clip, max_eq_left h]
  · intro h; simp [clip, min_eq_left (h.trans (le_max_right 0 r))]

def pdf (u : ℝ) := (√u)^5 * exp (-u) / Gamma (7/2)
def P (x : ℝ) := ∫ u in (0:ℝ)..x, pdf u
def t (s v : ℝ) := v / √(d s v)
def arg (s z v : ℝ) := 2*z / d s v
def kernel (s z u : ℝ) := u^6 * exp ((-2*z/3)*(1-(s-3)*u^2))
def coeff (s z : ℝ) := 2/(3*Gamma (7/2))*(s-3)*(2*z)^((7:ℝ)/2)

theorem pdf_eq {u : ℝ} (hu : 0 ≤ u) :
    pdf u = u^((7:ℝ)/2-1) * exp (-u) / Gamma (7/2) := by
  rw [pdf, sqrt_eq_rpow, ← rpow_mul_natCast hu]
  norm_num

theorem Pd (x : ℝ) : HasDerivAt P (pdf x) x := by
  have hc : Continuous pdf := by unfold pdf; fun_prop
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem dd (s v : ℝ) : HasDerivAt (d s) (2*(s-3)*v) v := by
  convert! (((hasDerivAt_id' v).pow 2).const_mul (s-3)).const_add 3 using 1
  norm_num
  ring

theorem td (h : 0 < d s v) :
    HasDerivAt (t s) (3/(√(d s v))^3) v := by
  convert! (hasDerivAt_id' v).div ((dd s v).sqrt h.ne') (sqrt_pos.mpr h).ne' using 1
  field_simp
  rw [sq_sqrt h.le]
  unfold d
  ring

theorem ad (z : ℝ) (h : 0 < d s v) :
    HasDerivAt (arg s z) (-(2*z)*(2*(s-3)*v)/(d s v)^2) v := by
  convert! (hasDerivAt_const v (2*z)).div (dd s v) h.ne' using 1
  ring

theorem match_kernel (hz : 0 ≤ z) (h : 0 < d s v) :
    v^5 * (pdf (arg s z v) * (-(2*z)*(2*(s-3)*v)/(d s v)^2)) +
      coeff s z * (kernel s z (t s v) * (3/(√(d s v))^3)) = 0 := by
  have e : (-2*z/3)*(1-(s-3)*(t s v)^2) = -arg s z v := by
    rw [t, div_pow, sq_sqrt h.le, arg]
    field_simp
    unfold d
    ring
  have a : (2*z)^((7:ℝ)/2) = (√(2*z))^7 := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast (by positivity : 0 ≤ 2*z)]
    norm_num
  have hg : 0 < Gamma (7/2) := Gamma_pos_of_pos (by norm_num)
  rw [kernel, e, coeff, a, pdf, arg, sqrt_div (by positivity), t]
  field_simp
  rw [show (√(d s v))^4 = (d s v)^2 by rw [show 4 = 2*2 by decide, pow_mul, sq_sqrt h.le],
      sq_sqrt (by positivity : 0 ≤ 2*z)]
  ring

def endpoint (s z v : ℝ) := v^5 * (P (arg s z v) - P 2)
def prim (s z v : ℝ) := endpoint s z v + coeff s z *
  ∫ u in (0:ℝ)..t s v, kernel s z u
def raw (s z v : ℝ) := 5*v^4 * P (min 2 (arg s z v))
def diff (s z v : ℝ) := raw s z v - 5*v^4 * P 2

theorem prim_d (hz : 0 ≤ z) (h : 0 < d s v) :
    HasDerivAt (prim s z) (5*v^4*(P (arg s z v)-P 2)) v := by
  have hc : Continuous (kernel s z) := by unfold kernel; fun_prop
  have hK := integral_hasDerivAt_right (hc.intervalIntegrable 0 (t s v))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp := ((Pd _).comp v (ad z h)).sub_const (P 2)
  convert! ((((hasDerivAt_id' v).pow 5).mul hp).add
    ((hK.comp v (td h)).const_mul (coeff s z))) using 1
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one]
  linear_combination -(match_kernel hz h)

theorem diff_int (hs : 0 < s) (z : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (diff s z) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun x => (Pd x).continuousAt
  have hd : ContinuousOn (arg s z) (Icc a b) := fun v hv =>
    (ad z (positive hs ⟨ha.trans hv.1, hv.2.trans hb⟩)).continuousAt.continuousWithinAt
  unfold diff raw
  fun_prop

theorem inactive (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hout : b ≤ lo s z ∨ hi s z ≤ a) :
    (∫ v in a..b, diff s z v) = 0 := by
  have e : (∫ v in a..b, diff s z v) = ∫ _ in a..b, (0:ℝ) := by
    apply integral_congr_Ioo_of_le hab
    intro v hv
    have h : v ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hv.1, hv.2.trans_le hb⟩
    have he : d s v ≤ z := le_of_not_gt fun g => by
      obtain ⟨l,r⟩ := (window s z h).mp g
      rcases hout with h'|h' <;> linarith [hv.1,hv.2]
    have hm : 2 ≤ arg s z v := (le_div_iff₀ (positive hs (Ioo_subset_Icc_self h))).mpr (by linarith)
    simp [diff, raw, min_eq_left hm]
  simpa using e

theorem active (hs : 0 < s) (hz : 0 ≤ z) :
    (∫ v in lo s z..hi s z, diff s z v) = prim s z (hi s z) - prim s z (lo s z) := by
  obtain ⟨ha,hab,hb⟩ := bounds s z
  have h (v) (hv : v ∈ Icc (lo s z) (hi s z)) :=
    positive hs (show v ∈ Icc (0:ℝ) 1 from ⟨ha.trans hv.1, hv.2.trans hb⟩)
  refine integral_eq_sub_of_hasDerivAt_of_le hab
    (fun v hv => (prim_d hz (h v hv)).continuousAt.continuousWithinAt) ?_ (diff_int hs z ha hab hb)
  intro v hv
  have hh := (window s z (show v ∈ Ioo (0:ℝ) 1 from ⟨ha.trans_lt hv.1,hv.2.trans_le hb⟩)).mpr hv
  have hd := h v (Ioo_subset_Icc_self hv)
  have hm : arg s z v ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  rw [diff, raw, min_eq_right hm, ← mul_sub]
  exact prim_d hz hd

theorem weight (c : ℝ) : (∫ v in (0:ℝ)..1, 5*v^4*c) = c := by
  have h (v : ℝ) : HasDerivAt (fun u => u^5*c) (5*v^4*c) v := by
    convert! ((hasDerivAt_id' v).pow 5).mul_const c using 1
    norm_num
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    ((show Continuous (fun v : ℝ => 5*v^4*c) by fun_prop).intervalIntegrable _ _)]
  simp

theorem direct (hs : 0 < s) (hz : 0 ≤ z) :
    (∫ v in (0:ℝ)..1, raw s z v) = P 2 +
      (endpoint s z (hi s z) - endpoint s z (lo s z) +
        coeff s z * ∫ u in t s (lo s z)..t s (hi s z), kernel s z u) := by
  obtain ⟨ha,hab,hb⟩ := bounds s z
  have h1 := diff_int hs z le_rfl ha (hab.trans hb)
  have h2 := diff_int hs z ha hab hb
  have h3 := diff_int hs z (ha.trans hab) hb le_rfl
  have hK : Continuous (kernel s z) := by unfold kernel; fun_prop
  have eq : raw s z = fun v => diff s z v + 5*v^4*P 2 := by ext; simp [diff]
  rw [eq, integral_add ((h1.trans h2).trans h3)
    ((show Continuous (fun v : ℝ => 5*v^4*P 2) by fun_prop).intervalIntegrable _ _),
    weight, ← integral_add_adjacent_intervals (h1.trans h2) h3,
    ← integral_add_adjacent_intervals h1 h2, inactive hs le_rfl ha (hab.trans hb) (.inl le_rfl),
    inactive hs (ha.trans hab) hb le_rfl (.inr le_rfl), active hs hz, prim, prim,
    ← integral_interval_sub_left (hK.intervalIntegrable 0 (t s (hi s z)))
      (hK.intervalIntegrable 0 (t s (lo s z)))]
  ring

theorem degenerate (z : ℝ) :
    (∫ v in (0:ℝ)..1, raw 3 z v) = P (min 2 (2*z/3)) := by
  simpa [raw, arg, d] using weight (P (min 2 (2*z/3)))

theorem raw_xy (s z v : ℝ) :
    raw s z v = 5*v^4 * P (min 4 (4*z/d s v)/2) := by
  have e : 4*z/d s v = 2 * arg s z v := by unfold arg; ring
  rw [raw, e]
  rcases le_total 2 (arg s z v) with h|h
  · rw [min_eq_left h, min_eq_left (by linarith : 4 ≤ 2 * arg s z v)]
    norm_num
  · rw [min_eq_right h, min_eq_right (by linarith : 2 * arg s z v ≤ 4)]
    ring_nf

theorem unit_panel (s z a b : ℝ) :
    (∫ u in a..b, kernel s z u) =
      (b-a) * ∫ w in (0:ℝ)..1, kernel s z (a+(b-a)*w) := by
  have hc : Continuous (kernel s z) := by unfold kernel; fun_prop
  have hd (w : ℝ) : HasDerivAt (fun r => a+(b-a)*r) (b-a) w := by
    simpa using ((hasDerivAt_id' w).const_mul (b-a)).const_add a
  have h := integral_comp_mul_deriv (a := 0) (b := 1)
    (fun w _ => hd w) continuousOn_const hc
  rw [intervalIntegral.integral_mul_const] at h
  rw [mul_comm]
  simpa [Function.comp_def, add_sub_cancel] using h.symm

end HGM.Reference.SevenDirect
