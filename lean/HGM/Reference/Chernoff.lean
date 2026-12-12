module
public import HGM.Fourier.Transform

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real HGM.Normal
namespace HGM.Reference.Chernoff

variable {k : ℕ} [NeZero k] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {R : Fin k → Ω → ℝ} {c : Fin k → ℕ} {a : Fin k → ℝ} {t : ℝ}

def topWeight (a : Fin k → ℝ) := Finset.univ.sup' Finset.univ_nonempty a
def total (a : Fin k → ℝ) (R : Fin k → Ω → ℝ) (ω : Ω) := ∑ j, a j * R j ω
def penalty (c : Fin k → ℕ) (a : Fin k → ℝ) (t : ℝ) :=
  (∑ j, (c j : ℝ) * log (1-2*t*a j))/2

theorem top_pos (ha : ∀ j, 0 < a j) : 0 < topWeight a :=
  (ha 0).trans_le (Finset.le_sup' a (Finset.mem_univ _))

theorem domain (ha : ∀ j, 0 < a j) (ht : 0 < t) (hu : t < 1/(2*topWeight a)) (j) :
    2*t*a j < 1 := by
  have hm := top_pos ha
  have hj : a j ≤ topWeight a := Finset.le_sup' a (Finset.mem_univ _)
  nlinarith [(lt_div_iff₀ (by positivity : 0 < 2*topWeight a)).mp hu]

theorem chi_mgf {X : Ω → ℝ} {m : ℕ} {u : ℝ} (hm : 0 < m)
    (hmX : Measurable X) (hl : μ.map X = chi m) (hu : 2*u < 1) :
    mgf X μ u = (1-2*u)^(-((m:ℝ)/2)) := by
  have hp : 0 < (m:ℝ)/2 := by positivity
  have h := Fourier.gamma_complexMGF hp (show ((↑(2*u) : ℂ)).re < 1 from hu)
  rw [complexMGF_ofReal] at h
  have hr : mgf id (gammaMeasure (m/2) 1) (2*u) = (1-2*u)^(-((m:ℝ)/2)) := by
    apply Complex.ofReal_injective
    rw [h, Complex.ofReal_cpow (sub_pos.mpr hu).le]
    simp
  have he := (gamma_unit_rate ((m:ℝ)/2) (by norm_num : (0:ℝ) < 1/2)).map_eq
  change (chi m).map _ = _ at he
  rw [← hl, Measure.map_map (by fun_prop) hmX] at he
  rw [← he, mgf_map (by fun_prop) (by fun_prop)] at hr
  simpa [Function.comp_def, mgf_const_mul] using hr

theorem moment (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j)
    (hi : iIndepFun R μ) (hm : ∀ j, Measurable (R j)) (hl : ∀ j, μ.map (R j) = chi (c j))
    (ht : 0 < t) (hu : t < 1/(2*topWeight a)) :
    mgf (total a R) μ t = exp (-penalty c a t) := by
  let Y := fun j ω => a j * R j ω
  have hy : iIndepFun Y μ := hi.comp (fun j x => a j*x) (by intro; fun_prop)
  have he : total a R = ∑ j, Y j := by ext; simp [total,Y,Finset.sum_apply]
  rw [he, hy.mgf_sum (by intro; unfold Y; fun_prop), penalty, Finset.sum_div,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  have hh : 2*(a j*t) < 1 := by linarith [domain ha ht hu j]
  unfold Y
  rw [mgf_const_mul, chi_mgf (hc j) (hm j) (hl j) hh,
    Real.rpow_def_of_pos (sub_pos.mpr hh), show 2*(a j*t)=2*t*a j by ring]
  congr 1
  ring


def U (c : Fin k → ℕ) (a : Fin k → ℝ) (t : ℝ) := (30-penalty c a t)/t

theorem tail [IsProbabilityMeasure μ] (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j)
    (hi : iIndepFun R μ) (hm : ∀ j, Measurable (R j)) (hl : ∀ j, μ.map (R j) = chi (c j))
    (ht : 0 < t) (hu : t < 1/(2*topWeight a)) :
    μ.real {ω | U c a t ≤ total a R ω} ≤ exp (-30) := by
  have he := moment ha hc hi hm hl ht hu
  have hint : Integrable (fun ω => exp (t * total a R ω)) μ := by
    by_contra h
    rw [mgf, integral_undef h] at he
    exact (exp_pos _).ne he
  refine (measure_ge_le_exp_mul_mgf _ ht.le hint).trans_eq ?_
  rw [he, ← exp_add, U]
  congr 1
  field_simp
  ring

/-- Exact real counterpart of linspace(.01,.495,64) / max(a). -/
def candidate (a : Fin k → ℝ) (j : Fin 64) :=
  (0.01 + (0.495-0.01)*(j.val:ℝ)/63)/topWeight a

theorem candidate_strict (ha : ∀ j, 0 < a j) : StrictMono (candidate a) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (top_pos ha)
  have h : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  linarith

theorem candidate_range (ha : ∀ j, 0 < a j) (j : Fin 64) :
    0 < candidate a j ∧ candidate a j < 1/(2*topWeight a) := by
  have hm := top_pos ha
  have hj : (j.val:ℝ) ≤ 63 := by exact_mod_cast (show j.val ≤ 63 by omega)
  unfold candidate
  constructor
  · positivity
  · field_simp
    linarith

def bound (c : Fin k → ℕ) (a : Fin k → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => U c a (candidate a j))

theorem minimum_tail [IsProbabilityMeasure μ] (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j)
    (hi : iIndepFun R μ) (hm : ∀ j, Measurable (R j)) (hl : ∀ j, μ.map (R j) = chi (c j)) :
    μ.real {ω | bound c a ≤ total a R ω} ≤ exp (-30) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => U c a (candidate a j))
  rw [bound, hj]
  exact tail ha hc hi hm hl (candidate_range ha j).1 (candidate_range ha j).2

theorem normal_tail (S : Spectrum k) (b : OrthonormalBasis (Index S) ℝ (Space S))
    (ha : ∀ j, 0 < a j) :
    (standard (Index S)).real {ω | bound S.mult a ≤ total a (Normal.R S b) ω} ≤ exp (-30) :=
  minimum_tail ha S.mult_pos (independent S b) (measurable_R S b) (R_law S b)

theorem axes (S : Spectrum k) (b : OrthonormalBasis (Index S) ℝ (Space S)) :
    (standard (Index S)).real {ω | bound S.mult (fun _ => 1) ≤ X S b ω} ≤ exp (-30) ∧
    (standard (Index S)).real {ω | bound S.mult S.lam ≤ Y S b ω} ≤ exp (-30) := by
  constructor
  · simpa [total, X] using normal_tail S b (a := fun _ => 1) (fun _ => one_pos)
  · exact normal_tail S b S.pos

end HGM.Reference.Chernoff
