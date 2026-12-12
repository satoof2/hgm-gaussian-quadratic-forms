module

public import HGM.Connection.Integrability
public import HGM.Connection.ProbabilityExtension

@[expose] public section
set_option maxHeartbeats 1000000


noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix
namespace HGM.Connection.Frobenius

variable {k : ℕ} (s : Spectrum k) (j : Fin k) (σ : ℝ)

def balance (u : ℝ) (m : Vec k) := ∑ i, (s.lam i - (s.lam j + u)) * m i

theorem balance_deriv {f : ℝ → Vec k} {t : ℝ}
    (hd : HasDerivAt f (σ • (A s j (σ*t) *ᵥ f t)) t)
    (hn : ∀ i, s.lam j + σ*t - s.lam i ≠ 0) :
    HasDerivAt (fun r => balance s j (σ*r) (f r)) 0 t := by
  let g := fun i => σ * ((s.mult i : ℝ) * ((∑ l, f t l)/2) - (s.n:ℝ)/2 * f t i)
  have hz : ∑ i, g i = 0 := by
    unfold g Spectrum.n
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Nat.cast_sum]
    ring
  have dw (i : Fin k) : HasDerivAt (fun r => s.lam i - (s.lam j + σ*r)) (-σ) t := by
    simpa using! ((((hasDerivAt_id' t).const_mul σ).const_add (s.lam j)).const_sub (s.lam i))
  rw [← hz]
  apply HasDerivAt.fun_sum (u := Finset.univ) (A := fun i r => (s.lam i - (s.lam j + σ*r)) * f r i)
  intro i _
  convert! (dw i).mul (hasDerivAt_pi.mp hd i) using 1
  simp only [Pi.smul_apply, smul_eq_mul, A, split_action, g]
  field_simp [hn i]
  ring

theorem mode_limit (hj : Internal j) :
    Tendsto (sol s j σ j) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ) ^ rho s j • basis j)) := by
  have h : ContinuousAt (fun t : ℝ => t ^ rho s j) 0 :=
    continuousAt_id.rpow_const (Or.inr (rho_nonneg s j hj))
  have ha := (at_zero s j σ hj j).1.continuousAt
  have he : a s j σ j 0 = basis j := congrArg Prod.fst ((initial s j σ j).trans (seed_j s j))
  have hh := (h.smul ha).tendsto
  simp only [Pi.smul_apply',he] at hh
  exact hh.congr' ((leading s j σ hj).1.mono fun _ h => h.symm)

theorem mode_balance (hj : Internal j) (hσ : σ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), balance s j (σ*t) (sol s j σ j t) = 0 := by
  let f := fun t => balance s j (σ*t) (sol s j σ j t)
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f 0 t := by
    filter_upwards [solves s j σ hj hσ j, (regular s j σ).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hr (hp : 0 < t)
    apply balance_deriv s j σ ht
    intro i
    by_cases hi : i = j
    · subst i
      simpa using! mul_ne_zero hσ hp.ne'
    exact hr i hi
  have hc : Continuous (fun p : ℝ × Vec k => balance s j (σ*p.1) p.2) := by
    unfold balance
    fun_prop
  have hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hc.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds (mode_limit s j σ hj))
    have he : balance s j (σ*0) ((0:ℝ)^rho s j • basis j) = 0 := by
      simp [balance, basis, Pi.single_apply, mul_ite]
    rw [show (𝓝 (0:ℝ)) = 𝓝 (balance s j (σ*0) ((0:ℝ)^rho s j • basis j)) from congrArg nhds he.symm]
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  apply tendsto_nhds_unique (f := f) _ hl
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hr] with u hu
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) r).isPreconnected
    (f := f) (fun _ h => (H h).differentiableAt.differentiableWithinAt)
    (fun _ h => (H h).deriv) ht hu

/-- Change only the side σu > 0, with σ = ±1. -/
def bump (u : ℝ) : Vec k := if 0 < σ*u then sol s j σ j (σ*u) else 0

theorem bump_laws (hj : Internal j) (hσ : σ * σ = 1) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ),
      HasDerivAt (bump s j σ) (A s j u *ᵥ bump s j σ u) u ∧
      balance s j u (bump s j σ u) = 0 ∧
      (0 < σ*u → bump s j σ u ≠ 0) := by
  have hn : σ ≠ 0 := by intro h; simp [h] at hσ
  have h := (fundamental s j σ hj hn).and (mode_balance s j σ hj hn)
  have ht : Tendsto (fun u : ℝ => σ*u) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_const_nhds (x := σ)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_nhdsWithin_iff.mp h)]
    with u (hu : u ≠ 0) H
  have hc : ContinuousAt (fun x : ℝ => σ*x) u := by fun_prop
  rcases lt_or_gt_of_ne (mul_ne_zero hn hu) with hneg|hp
  · have he : bump s j σ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hc.eventually (gt_mem_nhds hneg)] with x hx
      exact ite_eq_right (not_lt.mpr (le_of_lt hx))
    rw [he.eq_of_nhds, Matrix.mulVec_zero]
    exact ⟨(hasDerivAt_const u (0 : Vec k)).congr_of_eventuallyEq he,
      by simp [balance], fun h => (not_le_of_gt hneg h.le).elim⟩
  have he : bump s j σ =ᶠ[𝓝 u] fun x => sol s j σ j (σ*x) := by
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with x hx
    exact ite_eq_left hx
  obtain ⟨⟨hi,hd⟩,hb⟩ := H hp
  rw [he.eq_of_nhds]
  have eq : σ*(σ*u) = u := by rw [← mul_assoc, hσ, one_mul]
  refine ⟨?_, by rwa [eq] at hb, fun _ => hi.ne_zero j⟩
  have d := (hd j).scomp u ((hasDerivAt_id' u).const_mul σ)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [Function.comp_def, mul_one, smul_smul, hσ, one_smul, eq] using! d

theorem bump_cont (hj : Internal j) (hr : 0 < rho s j) : ContinuousAt (bump s j σ) 0 := by
  have h := (mode_limit s j σ hj).comp
    (show Tendsto (fun u : ℝ => σ*u) (𝓝 0) (𝓝 0) by
      simpa using! (tendsto_const_nhds (x := σ)).mul (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)))
  rw [Real.zero_rpow hr.ne', zero_smul] at h
  rw [ContinuousAt, show bump s j σ 0 = 0 by simp [bump], tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro u
  simp only [bump, Function.comp_apply]
  split <;> simp

open Crossing (State C0 D0)
variable (x : ℝ)

/-- Fixed-x local equations, without any probability or positivity condition on the state. -/
structure LocalPair (m : ℝ → Vec k) (w : ℝ → State k) : Prop where
  cont : ContinuousAt w 0
  laws : ∀ᶠ u in 𝓝[≠] (0:ℝ),
    HasDerivAt m (A s j u *ᵥ m u) u ∧ balance s j u (m u) = 0 ∧
    HasDerivAt w (C0 s x j u (w u) + D0 s x (m u)) u

private theorem primitive_deriv {r : ℝ} {w g : ℝ → State k}
    (hp : Primitive (-r) r w g) (hr : 0 < r) {u : ℝ} (hu : u ∈ Ioo (-r) r)
    (hg : ContinuousAt g u) : HasDerivAt w (g u) u := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hn := Icc_mem_nhds hu.1 hu.2
  have d := intervalIntegral.integral_hasDerivAt_right
    (subint hp.int h0 (Ioo_subset_Icc_self hu)) ⟨_,hn,hp.int.aestronglyMeasurable⟩ hg
  apply (d.add_const (w 0)).congr_of_eventuallyEq
  filter_upwards [hn] with t ht
  rw [hp.inc _ h0 _ ht, sub_add_cancel]

theorem response (hj : Internal j) (hσ : σ * σ = 1) (hx : 0 < x) :
    ∃ w : ℝ → State k, LocalPair s j x (bump s j σ) w ∧
      ∀ u, σ*u ≤ 0 → w u = 0 := by
  have H := bump_laws s j σ hj hσ
  obtain ⟨d,hd,hi⟩ := both_sides s j hj (H.mono fun _ h => h.1)
  let r := min d (s.lam j) / 2
  have hr : 0 < r := half_pos (lt_min hd (s.pos j))
  have rd : r < d := (half_lt_self (lt_min hd (s.pos j))).trans_le (min_le_left _ _)
  have rl : r < s.lam j := (half_lt_self (lt_min hd (s.pos j))).trans_le (min_le_right _ _)
  have hm : IntegrableOn (bump s j σ) (Icc (-r) r) :=
    hi.mono_set (fun _ ht => ⟨(neg_lt_neg rd).trans_le ht.1, ht.2.trans_lt rd⟩)
  have hc : ContinuousOn (C0 s x j) (Icc (-r) r) :=
    Crossing.C0_cont s j fun t ht => mul_pos hx (by linarith [ht.1])
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  obtain ⟨P,Q,_,h⟩ := connection hc h0 (D0 s x)
  let w := extend 0 P Q (fun t => D0 s x (bump s j σ t)) 0
  have hp : Primitive (-r) r w (fun t => C0 s x j t (w t) + D0 s x (bump s j σ t)) :=
    (h _ hm 0).2.1
  refine ⟨w, ⟨hp.cont.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hr) hr), ?_⟩, ?_⟩
  · filter_upwards [H, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)]
      with u hu ht
    have hn := Icc_mem_nhds ht.1 ht.2
    refine ⟨hu.1,hu.2.1, primitive_deriv hp hr ht ?_⟩
    exact ((hc.clm_apply hp.cont).continuousAt hn).add
      ((D0 s x).continuous.continuousAt.comp hu.1.continuousAt)
  · intro u hu
    have hz : (∫ t in (0:ℝ)..u, Q t (D0 s x (bump s j σ t))) = ∫ _ in (0:ℝ)..u, (0 : State k) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hle : σ*t ≤ 0 := by
        rcases le_total 0 u with h|h
        · rw [uIcc_of_le h] at ht
          rcases le_total σ 0 with a|a
          · exact mul_nonpos_of_nonpos_of_nonneg a ht.1
          exact (mul_le_mul_of_nonneg_left ht.2 a).trans hu
        rw [uIcc_of_ge h] at ht
        rcases le_total σ 0 with a|a
        · exact (mul_le_mul_of_nonpos_left ht.1 a).trans hu
        exact mul_nonpos_of_nonneg_of_nonpos a ht.2
      simp [bump, not_lt.mpr hle]
    simp [w, extend, hz]

theorem superpose {m n : ℝ → Vec k} {w v : ℝ → State k}
    (h : LocalPair s j x m w) (g : LocalPair s j x n v) (c : ℝ) :
    LocalPair s j x (fun u => m u + c • n u) (fun u => w u + c • v u) := by
  refine ⟨h.cont.add (g.cont.const_smul c), ?_⟩
  filter_upwards [h.laws,g.laws] with u hu gu
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    exact hu.1.add (gu.1.const_smul c)
  · have he : balance s j u (m u + c • n u) = balance s j u (m u) + c * balance s j u (n u) := by
      simp only [balance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he,hu.2.1,gu.2.1,mul_zero,add_zero]
  · rw [map_add, map_smul, map_add, map_smul, add_add_add_comm, ← smul_add]
    exact hu.2.2.add (gu.2.2.const_smul c)

theorem zero_pair : LocalPair s j x (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuousAt_const, .of_forall fun u => ?_⟩
  simp only [Matrix.mulVec_zero, map_zero, add_zero]
  exact ⟨hasDerivAt_const _ _, by simp [balance], hasDerivAt_const _ _⟩

/-- Any local pair admits a real family of extensions agreeing on the prescribed side.
The changed M values distinguish all parameters at every sufficiently small σt. -/
theorem freedom (hj : Internal j) (hσ : σ * σ = 1) (hx : 0 < x)
    {m : ℝ → Vec k} {w : ℝ → State k} (h : LocalPair s j x m w) :
    ∃ M : ℝ → ℝ → Vec k, ∃ W : ℝ → ℝ → State k,
      (∀ c, LocalPair s j x (M c) (W c)) ∧
      (∀ c u, σ*u ≤ 0 → M c u = m u ∧ W c u = w u) ∧
      (∀ c u, M c u = m u + c • bump s j σ u) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective fun c => M c (σ*t)) ∧
      (0 < rho s j → ContinuousAt m 0 → ∀ c, ContinuousAt (M c) 0) := by
  obtain ⟨v,hv,hz⟩ := response s j σ x hj hσ hx
  refine ⟨fun c u => m u + c • bump s j σ u, fun c u => w u + c • v u,
    superpose s j x h hv, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro c u hu
    simp [bump, not_lt.mpr hu, hz u hu]
  · have hn : σ ≠ 0 := by intro e; simp [e] at hσ
    filter_upwards [fundamental s j σ hj hn, self_mem_nhdsWithin] with t ht (hp : 0 < t)
    have he : bump s j σ (σ*t) = sol s j σ j t := by
      simp [bump, ← mul_assoc, hσ, hp]
    intro c d hcd
    rw [he] at hcd
    exact smul_left_injective ℝ (ht.1.ne_zero j) (add_left_cancel hcd)
  · exact fun hr hm c => hm.add ((bump_cont s j σ hj hr).const_smul c)

end HGM.Connection.Frobenius
