module

public import HGM.Connection.Continuity
public import HGM.Connection.Extension
public import HGM.Connection.Residue

@[expose] public section
set_option maxHeartbeats 1000000


/-! T4 (4b), probability input. On each side of the crossing, the M block
is integrable because it differentiates a continuous monotone T block. -/
noncomputable section
open MeasureTheory Set Filter intervalIntegral ProbabilityTheory
open scoped Topology
namespace HGM.Connection.Crossing
open Normal
variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Index s) ℝ (Space s))
  (x : ℝ) (j : Fin k)

abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev State (k : ℕ) := ℝ × Vec k × Vec k
def y (t : ℝ) := x * (s.lam j + t)
def flux (t : ℝ) (w : State k) := (∑ i, s.lam i * w.2.2 i) / y s x j t

def C0 (t : ℝ) : State k →L[ℝ] State k :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => (x * flux s x j t w, 0, fun i =>
      x * ((s.mult i * flux s x j t w - w.2.2 i) / 2) / s.lam i)
    map_add' := by
      intro w v
      have e : flux s x j t (w+v) = flux s x j t w + flux s x j t v := by
        simp [flux,mul_add,Finset.sum_add_distrib,add_div]
      ext <;> simp [e] <;> ring
    map_smul' := by
      intro r w
      have e : flux s x j t (r • w) = r * flux s x j t w := by
        simp only [flux,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm (s.lam _) r, ← Finset.mul_sum,mul_div_assoc]
      ext <;> simp [e] <;> ring }

def D0 : Vec k →L[ℝ] State k :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => (0, fun i => x * m i, fun i => -(x * m i) / s.lam i)
    map_add' := by intros; ext <;> simp <;> ring
    map_smul' := by intros; ext <;> simp <;> ring }

theorem blocks (t : ℝ) (w : State k) (m : Vec k) :
    C0 s x j t w + D0 s x m =
      (x * flux s x j t w, fun i => x * m i, fun i =>
        x * ((s.mult i * flux s x j t w - w.2.2 i) / 2 - m i) / s.lam i) := by
  ext <;> simp [C0,D0]; ring

theorem C0_cont {x a d : ℝ} (pos : ∀ t ∈ Icc a d, 0 < y s x j t) :
    ContinuousOn (C0 s x j) (Icc a d) := by
  apply continuousOn_clm_apply.mpr
  intro w
  have h : ContinuousOn (fun t => flux s x j t w) (Icc a d) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      (fun t ht => (pos t ht).ne')
  exact (continuousOn_const.mul h).prodMk (continuousOn_const.prodMk
    (continuousOn_pi.mpr fun i => (continuousOn_const.mul
      (((continuousOn_const.mul h).sub continuousOn_const).div_const _)).div_const _))

def W (t : ℝ) : State k :=
  let r := y s x j t
  ((moments s b).F x r, fun i => (moments s b).T i x r, fun i => (moments s b).S i x r)
def input (t : ℝ) : Vec k := fun i => (moments s b).M i x (y s x j t)

private theorem dy_coord (t : ℝ) : HasDerivAt (y s x j) x t := by
  simpa only [y, mul_one] using! ((hasDerivAt_id' t).const_add (s.lam j)).const_mul x

variable {x} {a d c : ℝ}

theorem W_cont (hx : 0 < x) (hy : ∀ t ∈ Icc a d, 0 < y s x j t) :
    ContinuousOn (W s b x j) (Icc a d) := by
  have hr : Continuous (y s x j) := by unfold y; fun_prop
  have hf := (continuous_F s b).comp (continuous_const (y := x) |>.prodMk hr)
  have ht := continuous_pi fun i => (T_cont s b i hx).comp hr
  have hs : ContinuousOn (fun t i => (moments s b).S i x (y s x j t)) (Icc a d) := by
    apply continuousOn_pi.mpr
    intro i t h
    exact ((S_cont s b i hx (hy t h)).comp (f := y s x j) (x := t)
      hr.continuousAt).continuousWithinAt
  exact hf.continuousOn.prodMk (ht.continuousOn.prodMk hs)

theorem T_mono (hx : 0 < x) (i : Fin k) : Monotone (fun t => (W s b x j t).2.1 i) := by
  intro t u h
  change (moments s b).T i x (y s x j t) ≤ (moments s b).T i x (y s x j u)
  rw [T_factor b i hx, T_factor b i hx]
  have hn : 0 < (s.n : ℝ) := by exact_mod_cast n_pos s
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx.le
    (gammaPDFReal_nonneg (show 0 < (s.n:ℝ)/2 by positivity) (by norm_num : (0:ℝ) < 1/2) x))
  apply setIntegral_mono_set (integrable_g s i).integrableOn
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  exact Eventually.of_forall fun _ h' => le_trans h' (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) hx.le) hx.le)

private theorem T_deriv (i : Fin k) {t : ℝ} {gap : Gap k}
    (p : (x, y s x j t) ∈ region s gap) :
    HasDerivAt (fun u => (W s b x j u).2.1 i) (x * input s b x j t i) t := by
  rw [mul_comm]
  exact ((partials_on b gap p).Ty i).comp t (dy_coord s x j t)

private theorem nonneg_deriv {f : ℝ → ℝ} {t v : ℝ} (h : Monotone f)
    (hd : HasDerivAt f v t) : 0 ≤ v := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd)
  filter_upwards with u
  rw [slope_def_field]
  rcases le_total t u with e|e
  · exact div_nonneg (sub_nonneg.mpr (h e)) (sub_nonneg.mpr e)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (h e)) (sub_nonpos.mpr e)

theorem input_side (hx : 0 < x)
    (gap : ∀ t ∈ Ioo a d, ∃ g, (x, y s x j t) ∈ region s g) :
    IntegrableOn (input s b x j) (Icc a d) := by
  have hi (i : Fin k) : IntegrableOn (fun t => input s b x j t i) (Icc a d) := by
    have hd : ∀ t ∈ Ioo a d, HasDerivAt (fun u => (W s b x j u).2.1 i)
        (x * input s b x j t i) t :=
      fun t ht => T_deriv s b j i (gap t ht).choose_spec
    have hc := (T_cont s b i hx).comp (show Continuous (y s x j) by unfold y; fun_prop)
    have hi := integrableOn_deriv_of_nonneg (g' := fun t => x * input s b x j t i)
      hc.continuousOn hd (fun t h => nonneg_deriv (T_mono s b j hx i) (hd t h))
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    simpa only [inv_mul_cancel_left₀ hx.ne'] using! hi.const_mul x⁻¹
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ)
  have he : input s b x j = fun t => ∑ i, L i (input s b x j t i) := by
    ext t l
    simp [L, Finset.sum_apply, Pi.single_apply]
  rw [he]
  exact integrable_finsetSum _ (fun i _ => (L i).integrable_comp (hi i))

theorem input_integrable (hx : 0 < x) (ha : a ≤ 0) (hd : 0 ≤ d)
    (gap : ∀ t ∈ Ioo a d, t ≠ 0 → ∃ g, (x, y s x j t) ∈ region s g) :
    IntegrableOn (input s b x j) (Icc a d) := by
  rw [← Icc_union_Icc_eq_Icc ha hd]
  exact (input_side s b j hx (a := a) (d := 0) fun t h =>
    gap t ⟨h.1,h.2.trans_le hd⟩ h.2.ne).union
    (input_side s b j hx fun t h => gap t ⟨ha.trans_lt h.1,h.2⟩ h.1.ne')

theorem W_deriv {t : ℝ} {gap : Gap k} (p : (x, y s x j t) ∈ region s gap) :
    HasDerivAt (W s b x j) (C0 s x j t (W s b x j t) + D0 s x (input s b x j t)) t := by
  have h := partials_on b gap p
  have hf := (weights p (partials_on b gap)).Fy
  rw [blocks]
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk (hasDerivAt_pi.mpr
    (fun i => T_deriv s b j i p)) (hasDerivAt_pi.mpr ?_))
  · have H := h.Fy.comp t (dy_coord s x j t)
    rw [hf, mul_comm] at H
    exact H
  · intro i
    have H := (h.Sy i).comp t (dy_coord s x j t)
    rw [S_y p h (ibp_on b gap) i, hf, mul_comm, ← mul_div_assoc] at H
    exact H

/-- A closed interval crossing exactly one spectral ray in its interior. -/
structure Window (s : Spectrum k) (x : ℝ) (j : Fin k) (a d : ℝ) : Prop where
  left : a < 0
  right : 0 < d
  pos : ∀ t ∈ Icc a d, 0 < y s x j t
  gaps : ∀ t ∈ Ioo a d, t ≠ 0 → ∃ g, (x, y s x j t) ∈ region s g

theorem window_exists (hx : 0 < x) (hj : Internal j) :
    ∃ a d, Window s x j a d := by
  obtain ⟨l,r,hl,hr⟩ := hj
  let i : Fin k := ⟨j.val-1, by omega⟩
  let m : Fin k := ⟨j.val+1, by omega⟩
  have hi : i < j := by simp [i, Fin.lt_def]; omega
  have hm : j < m := by simp [m, Fin.lt_def]
  refine ⟨s.lam i - s.lam j, s.lam m - s.lam j, sub_neg.mpr (s.ordered hi),
    sub_pos.mpr (s.ordered hm), ?_, ?_⟩
  · intro t ht
    exact mul_pos hx ((s.pos i).trans_le (by linarith [ht.1]))
  · intro t ht hn
    have low := ht.1
    have high := ht.2
    rcases lt_or_gt_of_ne hn with h|h
    · refine ⟨⟨i,j,by simp [i]; omega⟩,hx,?_,?_⟩
      · change s.lam i * x < x * (s.lam j + t)
        rw [mul_comm (s.lam i)]
        exact mul_lt_mul_of_pos_left (by linarith) hx
      · change x * (s.lam j + t) < s.lam j * x
        rw [mul_comm (s.lam j)]
        exact mul_lt_mul_of_pos_left (by linarith) hx
    · refine ⟨⟨j,m,rfl⟩,hx,?_,?_⟩
      · change s.lam j * x < x * (s.lam j + t)
        rw [mul_comm (s.lam j)]
        exact mul_lt_mul_of_pos_left (by linarith) hx
      · change x * (s.lam j + t) < s.lam m * x
        rw [mul_comm (s.lam m)]
        exact mul_lt_mul_of_pos_left (by linarith) hx

theorem probability_solution (hx : 0 < x) (h : Window s x j a d) :
    Solution a d (C0 s x j) (fun t => D0 s x (input s b x j t)) (W s b x j) := by
  have hw := W_cont s b j hx h.pos
  have hi := input_integrable s b j hx h.left.le h.right.le h.gaps
  refine Primitive.of_deriv hw (((C0_cont s j h.pos).clm_apply hw).integrableOn_Icc.add
    ((D0 s x).integrable_comp hi)) ?_
  exact fun t ht hn => W_deriv s b j (h.gaps t ht hn).choose_spec

/-- The same continuation works for either initial side and any value at zero. -/
theorem probability_connection (hx : 0 < x) (h : Window s x j a d) (hc : c ∈ Icc a d)
    {P Q} (e : Frame a d c (C0 s x j) P Q) {M : ℝ → Vec k}
    (hm : ∀ t ∈ Ioo a d, t ≠ 0 → input s b x j t = M t) :
    EqOn (W s b x j) (extend c P Q (fun t => D0 s x (M t)) (W s b x j c)) (Icc a d) := by
  apply representation e hc
  refine Primitive.congr (probability_solution s b j hx h) ?_
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff],
    show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff],
    show ∀ᵐ t : ℝ, t ≠ d by simp [ae_iff]] with t hn ha hd ht
  rw [hm t ⟨lt_of_le_of_ne ht.1 ha.symm,lt_of_le_of_ne ht.2 hd⟩ hn]

end HGM.Connection.Crossing
