module

public import HGM.Connection.ProbabilityExtension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
set_option maxHeartbeats 1000000


/-! Corollary 4. Stability on the entire crossing interval for L¹ inputs. -/
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
namespace HGM.Connection.Stability

variable {a b c t K : ℝ}

private theorem comparison {f : ℝ → ℝ} {B k : ℝ}
    (hf : ContinuousOn f (uIcc c t))
    (h : ∀ u ∈ uIcc c t, f u ≤ B + k * ∫ v in c..u, f v)
    (dir : c ≤ t ∧ 0 ≤ k ∨ t ≤ c ∧ k ≤ 0) :
    f t ≤ Real.exp (k * (t-c)) * B := by
  let F := fun u => B + k * ∫ v in c..u, f v
  let H := fun u => Real.exp (-(k * (u-c))) * F u
  have hi : IntegrableOn f (uIcc c t) := hf.integrableOn_Icc
  have cf : ContinuousOn F (uIcc c t) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_primitive_interval hi))
  have ch : ContinuousOn H (uIcc c t) :=
    (show Continuous (fun u => Real.exp (-(k * (u-c)))) by fun_prop).continuousOn.mul cf
  have hd (u : ℝ) (hu : u ∈ interior (uIcc c t)) :
      HasDerivAt H (Real.exp (-(k * (u-c))) * k * (f u - F u)) u := by
    have hI := integral_hasDerivAt_right (subint hi left_mem_uIcc (interior_subset hu))
      ((hf.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior u hu)
      (hf.continuousAt (mem_interior_iff_mem_nhds.mp hu))
    have hF : HasDerivAt F (k * f u) u := (hI.const_mul k).const_add B
    convert! ((((hasDerivAt_id' u).sub_const c).const_mul k).neg.exp.mul hF) using 1
    simp only [Pi.neg_apply]
    ring
  have diff : DifferentiableOn ℝ H (interior (uIcc c t)) :=
    fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  have he : H t ≤ H c := by
    rcases dir with ⟨ht,hk⟩ | ⟨ht,hk⟩
    · refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ch diff ?_
        left_mem_uIcc right_mem_uIcc ht
      intro u hu
      rw [(hd u hu).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hk)
        (sub_nonpos.mpr (h u (interior_subset hu)))
    · refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ch diff ?_
        right_mem_uIcc left_mem_uIcc ht
      intro u hu
      rw [(hd u hu).deriv]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hk)
        (sub_nonpos.mpr (h u (interior_subset hu)))
  have eq : H c = B := by simp [H,F]
  rw [eq] at he
  unfold H at he
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at he
  exact (h t right_mem_uIcc).trans he

theorem two_sided {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f (uIcc c t)) (hk : 0 ≤ K)
    (h : ∀ u ∈ uIcc c t, f u ≤ B + K * ∫ v in Ι c u, f v) :
    f t ≤ Real.exp (K * |t-c|) * B := by
  rcases le_total c t with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    refine comparison hf ?_ (.inl ⟨ht,hk⟩)
    intro u hu
    have hc := (uIcc_of_le ht ▸ hu : u ∈ Icc c t).1
    simpa only [uIoc_of_le hc, integral_of_le hc] using! h u hu
  · rw [abs_of_nonpos (sub_nonpos.mpr ht), mul_neg, ← neg_mul]
    refine comparison hf ?_ (.inr ⟨ht,neg_nonpos.mpr hk⟩)
    intro u hu
    have hc := (uIcc_of_ge ht ▸ hu : u ∈ Icc t c).2
    rw [integral_symm, integral_of_le hc, neg_mul_neg]
    simpa only [uIoc_of_ge hc] using! h u hu

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {A : ℝ → E →L[ℝ] E} {D : U →L[ℝ] E} {M N : ℝ → U} {W Z : ℝ → E}

theorem difference (hw : Solution a b A (fun u => D (M u)) W)
    (hz : Solution a b A (fun u => D (N u)) Z) :
    Solution a b A (fun u => D (M u - N u)) (fun u => W u - Z u) := by
  have he : (fun u => A u (W u - Z u) + D (M u - N u)) =
      fun u => (A u (W u) + D (M u)) - (A u (Z u) + D (N u)) := by
    funext u
    rw [map_sub, map_sub]
    abel
  unfold Solution
  rw [he]
  refine ⟨hw.int.sub hz.int, fun r hr t ht => ?_⟩
  rw [intervalIntegral.integral_sub (subint hw.int hr ht) (subint hz.int hr ht),
    hw.inc r hr t ht, hz.inc r hr t ht]
  abel


/-- The integral is over the unoriented subinterval between c and t.
No sign assumption on t − c and no pointwise bound on M is needed. -/
theorem integral_bound (hw : Solution a b A (fun u => D (M u)) W)
    (hz : Solution a b A (fun u => D (N u)) Z)
    (hm : IntegrableOn M (Icc a b)) (hn : IntegrableOn N (Icc a b))
    (hk : ∀ u ∈ Icc a b, ‖A u‖ ≤ K) (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖W t - Z t‖ ≤ ‖W c - Z c‖ + ‖D‖ * (∫ u in Icc a b, ‖M u - N u‖) +
      K * ∫ u in Ι c t, ‖W u - Z u‖ := by
  have h := difference hw hz
  have sub : Ι c t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hc ht)
  have iw : IntegrableOn (fun u => ‖W u - Z u‖) (Ι c t) :=
    h.cont.norm.integrableOn_Icc.mono_set sub
  have im : IntegrableOn (fun u => ‖M u - N u‖) (Icc a b) := (hm.sub hn).norm
  have hle : (∫ u in Ι c t, ‖M u - N u‖) ≤ ∫ u in Icc a b, ‖M u - N u‖ :=
    setIntegral_mono_set im (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall sub)
  have e := h.inc c hc t ht
  let f := fun u => A u (W u - Z u) + D (M u - N u)
  calc
    _ ≤ ‖W c - Z c‖ + ‖∫ u in c..t, f u‖ := by
      unfold f
      rw [e]
      simpa using! norm_add_le (W c - Z c) ((W t - Z t) - (W c - Z c))
    _ ≤ ‖W c - Z c‖ + ∫ u in Ι c t, ‖f u‖ :=
      add_le_add_right norm_integral_le_integral_norm_uIoc _
    _ ≤ ‖W c - Z c‖ + ∫ u in Ι c t, K * ‖W u - Z u‖ + ‖D‖ * ‖M u - N u‖ := by
      apply add_le_add_right
      refine setIntegral_mono_on (h.int.mono_set sub).norm
        ((iw.const_mul K).add ((im.mono_set sub).const_mul ‖D‖)) measurableSet_Ioc ?_
      intro u hu
      exact (norm_add_le _ _).trans (add_le_add
        (((A u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk u (sub hu)) (norm_nonneg _)))
        (D.le_opNorm _))
    _ ≤ _ := by
      rw [MeasureTheory.integral_add (iw.const_mul K) ((im.mono_set sub).const_mul ‖D‖),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left hle (norm_nonneg D)]

theorem pointwise (hw : Solution a b A (fun u => D (M u)) W)
    (hz : Solution a b A (fun u => D (N u)) Z)
    (hm : IntegrableOn M (Icc a b)) (hn : IntegrableOn N (Icc a b))
    (hk : ∀ u ∈ Icc a b, ‖A u‖ ≤ K) (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖W t - Z t‖ ≤ Real.exp (K * |t-c|) *
      (‖W c - Z c‖ + ‖D‖ * ∫ u in Icc a b, ‖M u - N u‖) := by
  have sub := uIcc_subset_Icc hc ht
  exact two_sided ((difference hw hz).cont.norm.mono sub)
    ((norm_nonneg _).trans (hk c hc)) (fun u hu => integral_bound hw hz hm hn hk hc (sub hu))

def supNorm {F : Type*} [NormedAddCommGroup F] (a b : ℝ) (f : ℝ → F) :=
  sSup ((fun u => ‖f u‖) '' Icc a b)

theorem supNorm_attained {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : ContinuousOn f (Icc a b)) (hc : c ∈ Icc a b) :
    ∃ u ∈ Icc a b, supNorm a b f = ‖f u‖ ∧ ∀ v ∈ Icc a b, ‖f v‖ ≤ ‖f u‖ := by
  obtain ⟨u,hu,h⟩ := isCompact_Icc.exists_isMaxOn ⟨c,hc⟩ hf.norm
  refine ⟨u,hu,IsGreatest.csSup_eq ⟨⟨u,hu,rfl⟩,?_⟩,fun _ hv => h hv⟩
  rintro _ ⟨v,hv,rfl⟩
  exact h hv

theorem uniform (ha : ContinuousOn A (Icc a b))
    (hw : Solution a b A (fun u => D (M u)) W)
    (hz : Solution a b A (fun u => D (N u)) Z)
    (hm : IntegrableOn M (Icc a b)) (hn : IntegrableOn N (Icc a b))
    (hc : c ∈ Icc a b) :
    supNorm a b (fun u => W u - Z u) ≤ Real.exp (supNorm a b A * (b-a)) *
      (‖W c - Z c‖ + ‖D‖ * ∫ u in Icc a b, ‖M u - N u‖) := by
  obtain ⟨u,_,hu,hk⟩ := supNorm_attained ha hc
  obtain ⟨t,ht,he,_⟩ := supNorm_attained (difference hw hz).cont hc
  rw [hu,he]
  refine (pointwise hw hz hm hn hk hc ht).trans ?_
  have hl : |t-c| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1,hc.2], by linarith [ht.2,hc.1]⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) (add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)))

/-- Corollary 4 for the actual F,T,S blocks of (4b). -/
theorem corollary4 {k : ℕ} (s : Spectrum k) (x : ℝ) (j : Fin k)
    {m n : ℝ → Crossing.Vec k} {w z : ℝ → Crossing.State k}
    (pos : ∀ u ∈ Icc a b, 0 < Crossing.y s x j u)
    (hw : Solution a b (Crossing.C0 s x j) (fun u => Crossing.D0 s x (m u)) w)
    (hz : Solution a b (Crossing.C0 s x j) (fun u => Crossing.D0 s x (n u)) z)
    (hm : IntegrableOn m (Icc a b)) (hn : IntegrableOn n (Icc a b))
    (hc : c ∈ Icc a b) :
    supNorm a b (fun u => w u - z u) ≤
      Real.exp (supNorm a b (Crossing.C0 s x j) * (b-a)) *
      (‖w c - z c‖ + ‖Crossing.D0 s x‖ * ∫ u in Icc a b, ‖m u - n u‖) :=
  uniform (Crossing.C0_cont s j pos) hw hz hm hn hc

end HGM.Connection.Stability
