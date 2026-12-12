module
public import HGM.Simplex
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
open MeasureTheory Set Real Finset
open scoped PowerSeries
namespace HGM.Reference.Gegenbauer
open HGM.Normal hiding X
open HGM.Normal.Simplex

variable {n : ℕ} {a : E (n+1)}

def monoW (d : Fin (n+1) → ℕ) (w : E (n+1)) := ∏ i, w i ^ d i

def rise (a : ℝ) (k : ℕ) := Gamma (a+k) / Gamma a

def moment (a : E (n+1)) (d : Fin (n+1) → ℕ) :=
  (∏ i, rise (a i) (d i)) / rise (∑ i, a i) (∑ i, d i)

theorem sum_pos' (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i :=
  Finset.sum_pos (fun i _ => ha i) univ_nonempty

private theorem wm : Measurable (weights (n := n)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases <;> simp [weights] <;> fun_prop

private theorem sm : MeasurableSet (simplex (n := n)) := by
  simp only [simplex, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp wm)

theorem support (ha : ∀ i, 0 < a i) :
    ∀ᵐ w ∂dirichlet a, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := by
  rw [dirichlet_density a ha]
  apply ae_map_iff wm.aemeasurable ?_ |>.mpr
  · apply ae_iff.mpr
    apply withDensity_absolutelyContinuous
    apply ae_iff.mp
    filter_upwards [ae_restrict_mem sm] with u hu
    exact ⟨hu,sum_weights u⟩
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem mono_int (ha : ∀ i, 0 < a i) (d : Fin (n+1) → ℕ) :
    Integrable (monoW d) (dirichlet a) := by
  let := dirichlet_prob a ha
  refine (integrable_const (1:ℝ)).mono' (show Measurable (monoW d) by unfold monoW; fun_prop).aestronglyMeasurable ?_
  filter_upwards [support ha] with w hw
  rw [Real.norm_eq_abs,monoW,abs_of_pos (prod_pos fun i _ => pow_pos (hw.1 i) _)]
  apply prod_le_one₀ (fun i _ => (pow_pos (hw.1 i) _).le)
  intro i hi
  exact pow_le_one₀ (hw.1 i).le ((single_le_sum (fun j _ => (hw.1 j).le) hi).trans_eq hw.2)

private theorem simplex_integral (ha : ∀ i, 0 < a i) {f : E (n+1) → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂dirichlet a) = ∫ u in simplex, density a u * f (weights u) := by
  have hd : Measurable (density a) := by
    have hw (i : Fin (n+1)) := (measurable_pi_apply i).comp (wm (n := n))
    unfold density
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ => (hw i).pow_const _)
  rw [dirichlet_density a ha,integral_map wm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun sm
  intro u hu
  have hp : 0 < density a u := mul_pos (div_pos (Gamma_pos_of_pos (sum_pos' ha))
    (prod_pos fun i _ => Gamma_pos_of_pos (ha i))) (prod_pos fun i _ => rpow_pos_of_pos (hu i) _)
  simp only [ENNReal.toReal_ofReal hp.le,smul_eq_mul]

theorem simplex_moment (ha : ∀ i, 0 < a i) (d : Fin (n+1) → ℕ) :
    (∫ w, monoW d w ∂dirichlet a) = moment a d := by
  let c := fun i => a i + d i
  have hc (i) : 0 < c i := add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  let := dirichlet_prob c hc
  have h1 := simplex_integral hc (measurable_const (a := (1:ℝ)))
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h1
  rw [simplex_integral ha (by unfold monoW; fun_prop)]
  calc
    _ = ∫ u in simplex, moment a d * density c u := by
      apply setIntegral_congr_fun sm
      intro u hu
      have hpow (i) : weights u i ^ (c i-1) = weights u i ^ (a i-1) * weights u i ^ d i := by
        rw [show c i-1 = (a i-1)+(d i:ℝ) by unfold c;ring,rpow_add (hu i),rpow_natCast]
      have he : ∑ i, c i = (∑ i, a i) + ↑(∑ i,d i) := by simp [c,sum_add_distrib]
      have hg := Gamma_pos_of_pos (sum_pos' ha)
      have hg' := Gamma_pos_of_pos (sum_pos' hc)
      have hprod := prod_pos (s := univ) (fun i _ => Gamma_pos_of_pos (hc i))
      simp only [density,monoW,moment,rise,hpow,prod_mul_distrib,prod_div_distrib,← he]
      change _ = ((∏ i, Gamma (c i)) / _ / _) * _
      field_simp
    _ = _ := by rw [integral_const_mul,← h1,mul_one]

theorem multinomial {R : Type} [CommSemiring R] (f : Fin (n+1) → R) (k : ℕ) :
    (∑ i, f i)^k = ∑ d ∈ piAntidiag univ k,
      (Nat.multinomial univ d : R) * ∏ i, f i ^ d i :=
  sum_pow_eq_sum_piAntidiag _ _ _

open PowerSeries
set_option maxHeartbeats 900000

def bin (a : ℝ) (k : ℕ) := rise a k / k.factorial
def atom (v : ℝ) : ℝ⟦X⟧ := (C (2*v) - X)*X
/-- Formal binomial expansion of (1 - 2v X + X²)^(-a). -/
def series (a v : ℝ) : ℝ⟦X⟧ := (mk (bin a)).subst (atom v)
def mean (v w : E (n+1)) := ∑ i, v i * w i

theorem subst_ok (v : ℝ) : HasSubst (atom v) :=
  HasSubst.of_constantCoeff_zero' (by simp [atom])

theorem expansion (a v : ℝ) {l N : ℕ} (hl : l ≤ N) :
    coeff l (series a v) = ∑ k ∈ range (N+1), bin a k * coeff l (atom v ^ k) := by
  rw [series,coeff_subst' (subst_ok v), finsum_eq_sum_of_support_subset _ (s := range (N+1))]
  · simp only [coeff_mk,smul_eq_mul]
  intro k hk
  by_contra h
  have hn : ¬ k ≤ l := by simp at h; omega
  apply hk
  simp [atom,mul_pow,coeff_mul_X_pow',hn]

private theorem atom_mean (v w : E (n+1)) (hw : ∑ i, w i = 1) :
    atom (mean v w) = ∑ i, C (w i) * atom (v i) := by
  simp only [atom,mean,← mul_assoc,mul_sub,← map_mul,← sum_mul,sum_sub_distrib,
    ← map_sum,hw,map_one,one_mul,mul_sum]
  congr 4
  funext i
  ring

theorem cancel_moment (ha : ∀ i, 0 < a i) {k : ℕ} {d : Fin (n+1) → ℕ}
    (hd : ∑ i, d i = k) :
    bin (∑ i, a i) k * (Nat.multinomial univ d : ℝ) * moment a d =
      ∏ i, bin (a i) (d i) := by
  subst k
  have he : (∏ i, ((d i).factorial:ℝ)) * (Nat.multinomial univ d : ℝ) =
      ((∑ i,d i).factorial:ℝ) := by exact_mod_cast Nat.multinomial_spec univ d
  have hr : 0 < rise (∑ i,a i) (∑ i,d i) :=
    div_pos (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (sum_pos' ha) (Nat.cast_nonneg _)))
      (Gamma_pos_of_pos (sum_pos' ha))
  have hp : 0 < ∏ i, ((d i).factorial:ℝ) := prod_pos fun i _ => by positivity
  have hf : 0 < ((∑ i,d i).factorial:ℝ) := by positivity
  simp only [bin,moment,prod_div_distrib]
  field_simp
  rw [← he]
  ring

def piece (v : E (n+1)) (l : ℕ) (d : Fin (n+1) → ℕ) :=
  coeff l (∏ i, atom (v i)^d i)

theorem expand_mean (v w : E (n+1)) (hw : ∑ i, w i = 1) (k l : ℕ) :
    coeff l (atom (mean v w)^k) = ∑ d ∈ piAntidiag univ k,
      (Nat.multinomial univ d:ℝ) * piece v l d * monoW d w := by
  rw [atom_mean v w hw, multinomial,map_sum]
  apply sum_congr rfl
  intro d _
  simp only [mul_pow,prod_mul_distrib,← map_pow,← map_prod,coeff_natCast_mul,
    coeff_C_mul,monoW,piece]
  ring

/-- Only indices of total degree at most l survive in coefficient l. -/
theorem product_expansion (a v : E (n+1)) (l : ℕ) :
    coeff l (∏ i, series (a i) (v i)) =
      ∑ k ∈ range (l+1), ∑ d ∈ piAntidiag univ k,
        (∏ i, bin (a i) (d i)) * piece v l d := by
  let term := fun i k => C (bin (a i) k) * atom (v i)^k
  have he : coeff l (∏ i, series (a i) (v i)) =
      coeff l (∏ i, ∑ k ∈ range (l+1), term i k) := by
    rw [coeff_prod, coeff_prod]
    apply sum_congr rfl
    intro p hp
    apply prod_congr rfl
    intro i hi
    have hle : p i ≤ l := (single_le_sum (f := fun j => p j)
      (fun j _ => Nat.zero_le _) hi).trans_eq (mem_finsuppAntidiag.mp hp).1
    rw [expansion _ _ hle]
    simp only [map_sum,term,coeff_C_mul]
  rw [he,prod_univ_sum (fun _ => range (l+1)) term,map_sum,sum_sigma']
  let S := Fintype.piFinset (fun _ : Fin (n+1) => range (l+1))
  have h0 (d : Fin (n+1) → ℕ) (h : ¬ (∑ i,d i) ≤ l) :
      coeff l (∏ i, term i (d i)) = 0 := by
    simp only [term,atom,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,
      ← mul_assoc,coeff_mul_X_pow',h,ite_false]
  rw [← sum_subset (filter_subset (fun d => (∑ i, d i) ≤ l) S)
    (fun d hd hn => h0 d fun h => hn (mem_filter.mpr ⟨hd,h⟩))]
  apply sum_bij (fun d _ => ⟨∑ i, d i,d⟩)
  · intro d hd
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hd).2),
      mem_piAntidiag.mpr ⟨rfl,fun i _ => mem_univ i⟩⟩
  · intro d _ e _ h
    exact congrArg Sigma.snd h
  · rintro ⟨k,d⟩ h
    obtain ⟨hk,hd⟩ := mem_sigma.mp h
    have he : ∑ i,d i = k := (mem_piAntidiag.mp hd).1
    have hle := he.trans_lt (mem_range.mp hk)
    refine ⟨d,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,Nat.le_of_lt_succ hle⟩,?_⟩
    · intro i
      exact mem_range.mpr ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hle)
    · simp [he]
  · intro d _
    simp only [term,prod_mul_distrib,← map_prod,coeff_C_mul,piece]

/-- The Dirichlet moment cancels both the multinomial and total shape factors. -/
theorem expected_coeff (ha : ∀ i, 0 < a i) (v : E (n+1)) (l : ℕ) :
    (∫ w, coeff l (series (∑ i,a i) (mean v w)) ∂dirichlet a) =
      coeff l (∏ i, series (a i) (v i)) := by
  let b := fun k d => bin (∑ i,a i) k * (Nat.multinomial univ d : ℝ) * piece v l d
  let f := fun k d w => b k d * monoW d w
  have hf (k d) : Integrable (f k d) (dirichlet a) := (mono_int ha d).const_mul _
  rw [product_expansion]
  calc
    _ = ∫ w, ∑ k ∈ range (l+1), ∑ d ∈ piAntidiag univ k, f k d w ∂dirichlet a := by
      apply integral_congr_ae
      filter_upwards [support ha] with w hw
      rw [expansion _ _ (le_refl l)]
      apply sum_congr rfl
      intro k _
      rw [expand_mean v w hw.2,mul_sum]
      apply sum_congr rfl
      intro d _
      unfold f b
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun d _ => hf k d)]
      apply sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun d _ => hf k d)]
      apply sum_congr rfl
      intro d hd
      unfold f b
      rw [integral_const_mul,simplex_moment ha,← cancel_moment ha (mem_piAntidiag.mp hd).1]
      ring

variable {α : ℝ}

theorem zero_coeff (hα : 0 < α) (v : ℝ) : coeff 0 (series α v) = 1 := by
  rw [expansion _ _ (le_refl 0)]
  simp [bin,rise,(Gamma_pos_of_pos hα).ne']

theorem one_group (a v : E 1) (ha : ∀ i, 0 < a i) :
    ∀ᵐ w ∂dirichlet a, mean v w = v 0 := by
  filter_upwards [support ha] with w hw
  have h : w 0 = 1 := by simpa using hw.2
  simp [mean,h]

private theorem shift (f : ℝ⟦X⟧) (l : ℕ) :
    coeff (l+1) (X*f) = coeff l f := by
  simp

theorem bin_step (hα : 0 < α) (l : ℕ) :
    bin α (l+1)*(l+1 : ℝ) = (α+l)*bin α l := by
  have hp : 0 < α+l := by positivity
  simp only [bin,rise,Nat.cast_add,Nat.cast_one,← add_assoc,Gamma_add_one hp.ne',
    Nat.factorial_succ,Nat.cast_mul]
  field_simp

private theorem bin_deriv (hα : 0 < α) :
    (1-X)*d⁄dX (mk (bin α)) = C α*mk (bin α) := by
  ext k
  rw [sub_mul,one_mul,map_sub,coeff_C_mul,coeff_derivative]
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff]; simpa using bin_step hα 0
  | succ k =>
    rw [shift,coeff_derivative,coeff_mk,coeff_mk,bin_step hα]
    push_cast
    ring

theorem series_deriv (hα : 0 < α) (v : ℝ) :
    (1-atom v)*d⁄dX (series α v) = C α * (C (2*v) - C 2*X)*series α v := by
  have he := congrArg (subst (atom v)) (bin_deriv hα)
  have hs := subst_ok v
  have ho : subst (atom v) (1 : ℝ⟦X⟧) = 1 := by rw [← coe_substAlgHom hs,map_one]
  have hc : subst (atom v) (C α) = C α := subst_C _
  simp only [subst_mul hs,subst_sub hs,ho,subst_X hs,hc] at he
  have hd : d⁄dX (atom v) = C (2*v)-C 2*X := by
    rw [atom,sub_mul,← sq,map_sub,derivative_C_mul_X,derivative_X_sq]
  rw [series,derivative_subst hs,hd,← mul_assoc]
  rw [he]
  ring

def T (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => v
  | k+2 => 2*v*T v (k+1) - T v k

/-- Coefficient k is power[k+1] for a single group of multiplicity 2α. -/
def logD (α v : ℝ) : ℝ⟦X⟧ := mk fun k => 2*α*T v (k+1)

private theorem quadratic (v : ℝ) (f : ℝ⟦X⟧) :
    (1-atom v)*f = f-X*(C (2*v)*f-X*f) := by unfold atom; ring

theorem logD_eq (α v : ℝ) :
    (1-atom v)*logD α v = C α * (C (2*v) - C 2*X) := by
  ext k
  rw [quadratic,map_sub,coeff_C_mul,map_sub]
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff,logD,T]; ring
  | succ k =>
    rw [shift,map_sub,coeff_C_mul,coeff_C_mul]
    cases k with
    | zero => simp [logD,T,coeff_zero_eq_constantCoeff]; ring
    | succ k =>
      rw [shift]
      simp only [logD,coeff_mk,coeff_C,coeff_X,show k+1+1 ≠ 1 by omega,
        show k+1+1 ≠ 0 by omega,ite_false]
      rw [show T v (k+1+1+1) = 2*v*T v (k+1+1) - T v (k+1) from T.eq_3 _ _]
      ring

theorem log_derivative (hα : 0 < α) (v : ℝ) :
    d⁄dX (series α v) = logD α v * series α v := by
  have hu : IsUnit (1 - atom v) := isUnit_iff_constantCoeff.mpr (by simp [atom])
  apply hu.mul_right_inj.mp
  rw [series_deriv hα,← mul_assoc,logD_eq]

theorem product_deriv (ha : ∀ i, 0 < a i) (v : E (n+1)) (s : Finset (Fin (n+1))) :
    d⁄dX (∏ i ∈ s, series (a i) (v i)) =
      (∑ i ∈ s, logD (a i) (v i)) * ∏ i ∈ s, series (a i) (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,Derivation.leibniz,ih,log_derivative (ha i)]
    simp only [smul_eq_mul]
    ring

def power (a v : E (n+1)) (l : ℕ) := ∑ i, 2*a i*T (v i) l

theorem recurrence (ha : ∀ i, 0 < a i) (v : E (n+1)) (k : ℕ) :
    let F := ∏ i, series (a i) (v i)
    coeff (k+1) F = (∑ j ∈ range (k+1), power a v (j+1)*coeff (k-j) F) / (k+1:ℝ) := by
  dsimp only
  rw [eq_div_iff (by positivity),← coeff_derivative,product_deriv ha,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [map_sum,logD,coeff_mk,power]

def G (α v : ℝ) (j : ℕ) := coeff j (series α v)

theorem gegen_step (hα : 0 < α) (v : ℝ) (j : ℕ) :
    2*v*((α+j)*G α v j) = (j+1:ℝ)*G α v (j+1) +
      (if j = 0 then 0 else (2*α+j-1)*G α v (j-1)) := by
  have he := congrArg (coeff j) (series_deriv hα v)
  rw [quadratic,map_sub,coeff_derivative,mul_assoc,coeff_C_mul,sub_mul,map_sub,
    coeff_C_mul,mul_assoc (C 2),coeff_C_mul] at he
  unfold G
  cases j with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul] at he
    simp only [Nat.cast_zero,ite_true] at *
    rw [coeff_zero_eq_constantCoeff]
    linarith
  | succ k =>
    rw [shift,map_sub,coeff_C_mul,coeff_derivative,shift] at he
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    cases k with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul] at he
      rw [coeff_zero_eq_constantCoeff]
      push_cast at *
      linarith
    | succ l =>
      rw [shift,coeff_derivative] at he
      push_cast at *
      linarith

/-- The two products in the coefficient of degree n-2k. -/
def R (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => R α k * (k-α)/(k+1:ℝ)

def D (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1/(α+1)
  | k+2 => D α (k+1)*(k+1:ℝ)/(α+k+2)

theorem D_next (α : ℝ) {p : ℕ} (hp : 0 < p) :
    D α (p+1) = D α p*p/(α+p+1) := by
  cases p with
  | zero => omega
  | succ p => rw [D]; push_cast; ring_nf

def factor (α : ℝ) (n k : ℕ) := n * R α k * D α (n-k) / 2

theorem factor_zero (_hα : 0 < α) (n : ℕ) :
    factor α (n+1) 0 = (∏ i ∈ range (n+1), (i+1:ℝ)/(α+i+1))/2 := by
  induction n with
  | zero => simp [factor,R,D]
  | succ n ih =>
    unfold factor at *
    simp only [Nat.sub_zero, R, mul_one] at *
    rw [prod_range_succ,D_next α (Nat.succ_pos n)]
    push_cast at *
    have he := (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp ih
    rw [← he]
    ring

theorem factor_update (hα : 0 < α) {n k : ℕ} (hk : 2*(k+1) ≤ n) :
    factor α n (k+1) = factor α n k * ((k:ℝ)-α)*(α+n-k)/((k+1:ℝ)*(n-k-1)) := by
  have he : n-k = n-(k+1)+1 := by omega
  have h : 0 < n-(k+1) := by omega
  unfold factor
  rw [R,he,D_next α h]
  have hp : 0 < (n:ℝ)-k-1 := by
    have : (k:ℝ)+1 < n := by exact_mod_cast (show k+1 < n by omega)
    linarith
  rw [Nat.cast_sub (by omega : k+1 ≤ n),Nat.cast_add,Nat.cast_one]
  have hq : 0 < α + (n - ((k:ℝ)+1)) + 1 := by linarith
  field_simp
  ring

def part (α v : ℝ) (n k : ℕ) :=
  if 2*k ≤ n then factor α n k * (α+↑(n-2*k)) * G α v (n-2*k) else 0

def up (α v : ℝ) (n k : ℕ) :=
  if 2*k ≤ n then factor α n k * (↑(n-2*k)+1) * G α v (n-2*k+1) else 0

def down (α v : ℝ) (n k : ℕ) :=
  if 2*k < n then factor α n k * (2*α+↑(n-2*k)-1) * G α v (n-2*k-1) else 0

theorem split_part (hα : 0 < α) (v : ℝ) (n k : ℕ) :
    2*v*part α v n k = up α v n k + down α v n k := by
  unfold part up down
  by_cases h : 2*k ≤ n
  · rw [ite_eq_left h,ite_eq_left h]
    have he := gegen_step hα v (n-2*k)
    split
    · rw [ite_eq_right (by omega : n-2*k ≠ 0)] at he
      linear_combination factor α n k * he
    · rw [ite_eq_left (by omega : n-2*k = 0)] at he
      linear_combination factor α n k * he
  · simp [h,show ¬ 2*k < n by omega]

private theorem first_part (hα : 0 < α) (v : ℝ) {n : ℕ} (hn : 0 < n) :
    part α v (n+1) 0 = up α v n 0 := by
  simp only [part,up,mul_zero,Nat.zero_le,ite_true,Nat.sub_zero,factor,R,
    D_next α hn,Nat.cast_add,Nat.cast_one]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← add_assoc α]
  field_simp

/-- Match the two neighboring degrees in 2v T_{n+1} = T_{n+2} + T_n.
When n = 2k the upward term is absent. -/
private theorem balance (hα : 0 < α) (v : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    part α v (n+2) (k+1) + part α v n k =
      up α v (n+1) (k+1) + down α v (n+1) k := by
  by_cases hk : 2*k ≤ n
  · have h : 0 < n-k := by omega
    have he : up α v (n+1) (k+1) =
        factor α (n+1) (k+1) * ↑(n-2*k) * G α v (n-2*k) := by
      unfold up
      split
      · rw [show n+1-2*(k+1)+1 = n-2*k by omega]
        rw [← Nat.cast_add_one,show n+1-2*(k+1)+1 = n-2*k by omega]
      · rw [show n-2*k=0 by omega]; simp
    rw [he]
    unfold part down
    rw [ite_eq_left (by omega : 2*(k+1) ≤ n+2),ite_eq_left hk,
      ite_eq_left (by omega : 2*k < n+1),show n+2-2*(k+1)=n-2*k by omega,
      show n+1-2*k=n-2*k+1 by omega,Nat.add_sub_cancel]
    unfold factor
    rw [show n+2-(k+1) = n-k+1 by omega,show n+1-(k+1)=n-k by omega,
      show n+1-k=n-k+1 by omega,R,D_next α h]
    have hp : 0 < α+↑(n-k)+1 := by positivity
    field_simp
    rw [Nat.cast_sub hk,Nat.cast_sub (by omega : k ≤ n)]
    push_cast
    simp only [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · simp [part,down,up,hk,show ¬ 2*(k+1) ≤ n+2 by omega,
      show ¬ 2*(k+1) ≤ n+1 by omega,show ¬ 2*k < n+1 by omega]

private theorem part_rec (hα : 0 < α) (v : ℝ) {n : ℕ} (hn : 0 < n)
    {L : ℕ} (hL : n+2 < L) :
    (∑ k ∈ range L, part α v (n+2) k) =
      2*v*(∑ k ∈ range L, part α v (n+1) k) - ∑ k ∈ range L, part α v n k := by
  have he := sum_congr (s₁ := range L) rfl (fun k _ => balance hα v hn k)
  have hu : up α v (n+1) L = 0 := by simp [up,show ¬ 2*L ≤ n+1 by omega]
  have hp : part α v (n+2) L = 0 := by simp [part,show ¬ 2*L ≤ n+2 by omega]
  have h₁ := sum_range_succ' (part α v (n+2)) L
  have h₂ := sum_range_succ' (up α v (n+1)) L
  rw [sum_range_succ,hp,first_part hα v (Nat.succ_pos n)] at h₁
  rw [sum_range_succ,hu] at h₂
  rw [sum_add_distrib,sum_add_distrib] at he
  simp_rw [mul_sum,split_part hα,sum_add_distrib]
  linarith

private theorem part_sum (hα : 0 < α) (v : ℝ) (n L : ℕ) (hL : n+1 < L) :
    (∑ k ∈ range L, part α v (n+1) k) = α*T v (n+1) := by
  have h0 : G α v 0 = 1 := zero_coeff hα v
  have h1 : G α v 1 = 2*v*α := by simpa [h0] using (gegen_step hα v 0).symm
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [sum_eq_single 0]
    · simp [part,factor,R,D,h1,T]
      field_simp
    · intro k _ hk
      simp [part,show ¬ 2*k ≤ 1 by omega]
    · simp [show 0 < L by omega]
  | one =>
    have h2 : G α v 2 = 2*α*(α+1)*v^2-α := by
      have e := gegen_step hα v 1
      norm_num [h1,h0] at e
      linarith
    rw [← sum_subset (s₁ := range 2) (range_mono (by omega : 2 ≤ L)) (by
      intro k _ hk
      rw [Finset.mem_range] at hk
      simp [part,show ¬ 2*k ≤ 1+1 by omega])]
    norm_num [sum_range_succ,part,factor,R,D,h0,h1,h2,T]
    field_simp
    ring
  | more n ih₀ ih₁ =>
    rw [part_rec hα v (Nat.succ_pos n) hL,ih₀ (by omega),ih₁ (by omega)]
    rw [show T v (n+2+1) = 2*v*T v (n+2) - T v (n+1) from T.eq_3 _ _]
    ring

theorem chebyshev (hα : 0 < α) (v : ℝ) {n : ℕ} (hn : 0 < n) :
    T v n = ∑ k ∈ range (n/2+1), factor α n k * (α+↑(n-2*k))*G α v (n-2*k)/α := by
  have he : (∑ k ∈ range (n+1), part α v n k) = α*T v n := by
    cases n with
    | zero => omega
    | succ n => exact part_sum hα v n _ (by omega)
  rw [← sum_subset (range_mono (show n/2+1 ≤ n+1 by omega)) (by
    intro k _ hk
    rw [Finset.mem_range] at hk
    simp [part,show ¬ 2*k ≤ n by omega])] at he
  rw [← sum_div,eq_div_iff hα.ne',mul_comm,← he]
  apply sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [part,ite_eq_left (by omega : 2*k ≤ n)]

theorem G_int (ha : ∀ i, 0 < a i) (v : E (n+1)) (l : ℕ) :
    Integrable (fun w => G (∑ i,a i) (mean v w) l) (dirichlet a) := by
  let f := fun d w => (Nat.multinomial univ d : ℝ) * piece v l d * monoW d w
  have hf (d) : Integrable (f d) (dirichlet a) := (mono_int ha d).const_mul _
  have h := integrable_finsetSum (range (l+1)) fun k _ =>
    (integrable_finsetSum (piAntidiag univ k) fun d _ => hf d).const_mul (bin (∑ i,a i) k)
  apply h.congr
  filter_upwards [support ha] with w hw
  simp only [G,expansion _ _ (le_refl l),expand_mean v w hw.2,f]

/-- The moment loop of distribution, before rounding to floating point. -/
theorem chebyshev_moment (ha : ∀ i, 0 < a i) (v : E (n+1)) {l : ℕ} (hl : 0 < l) :
    let α := ∑ i,a i
    let F := ∏ i, series (a i) (v i)
    (∫ w, T (mean v w) l ∂dirichlet a) =
      ∑ k ∈ range (l/2+1), factor α l k * (α+↑(l-2*k))*coeff (l-2*k) F/α := by
  dsimp only
  simp_rw [chebyshev (sum_pos' ha) _ hl]
  rw [integral_finsetSum _ (fun k _ => ((G_int ha v (l-2*k)).const_mul _).div_const _)]
  apply sum_congr rfl
  intro k _
  rw [integral_div,integral_const_mul]
  unfold G
  rw [expected_coeff ha v]

theorem degree_zero (ha : ∀ i, 0 < a i) (v : E (n+1)) :
    coeff 0 (∏ i, series (a i) (v i)) = 1 ∧
    (∫ w, T (mean v w) 0 ∂dirichlet a) = 1 := by
  let := dirichlet_prob a ha
  rw [← expected_coeff ha v]
  simp only [zero_coeff (sum_pos' ha),T,integral_const,probReal_univ,one_smul,and_self]

theorem mean_mem (ha : ∀ i, 0 < a i) {v : E (n+1)} (hv : ∀ i, v i ∈ Set.Icc (-1:ℝ) 1) :
    ∀ᵐ w ∂dirichlet a, mean v w ∈ Set.Icc (-1:ℝ) 1 := by
  filter_upwards [support ha] with w hw
  constructor
  · calc
      (-1:ℝ) = ∑ i, (-1:ℝ)*w i := by rw [← mul_sum,hw.2,mul_one]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i).1 (hw.1 i).le
  · calc
      mean v w ≤ ∑ i, 1*w i := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hv i).2 (hw.1 i).le
      _ = 1 := by simp [hw.2]

end HGM.Reference.Gegenbauer
