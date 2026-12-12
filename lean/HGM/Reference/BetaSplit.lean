module
public import HGM.Simplex
public import HGM.Direction.Identities
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real HGM.Normal HGM.Normal.Simplex
open scoped ENNReal
namespace HGM.BetaSplit
set_option maxHeartbeats 1500000
variable {n m k : ℕ}

def raw (c : Fin n → ℕ) := Measure.pi fun i => chi (c i)
def total (r : E n) := ∑ i, r i
def wt (c : Fin n → ℕ) := dirichlet (fun i => (c i : ℝ)/2)
def mean (d w : E n) := ∑ i, d i * w i
def avg (d r : E n) := mean d (proportions r)
def distLaw (c : Fin n → ℕ) (d : E n) := (wt c).map (mean d)

variable (c : Fin n → ℕ) (hc : ∀ i, 0 < c i)
include hc
theorem rawProb : IsProbabilityMeasure (raw c) := by
  let : ∀ i, IsProbabilityMeasure (chi (c i)) := fun i => chi_prob (hc i)
  unfold raw; infer_instance

theorem rawPos : ∀ᵐ r ∂raw c, ∀ i, 0 < r i := by
  let : ∀ i, IsProbabilityMeasure (chi (c i)) := fun i => chi_prob (hc i)
  refine ae_all_iff.mpr fun i => (measurePreserving_eval (fun j => chi (c j)) i).quasiMeasurePreserving.ae ?_
  rw [ae_iff]
  change chi (c i) {x | ¬ 0 < x} = 0
  simp only [not_lt]
  change chi (c i) (Iic 0) = 0
  rw [chi, gammaMeasure, withDensity_apply _ measurableSet_Iic, ← restrict_Iio_eq_restrict_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem wtLaw : (raw c).map proportions = wt c :=
  proportions_law _ (fun i => by have := hc i; positivity) (by norm_num : (0:ℝ) < 1/2)

omit hc in
theorem singleton (c : Fin 1 → ℕ) (h : ∀ i, 0 < c i) :
    wt c = Measure.dirac (fun _ => 1) := by
  let := rawProb c h
  rw [← wtLaw c h]
  trans (raw c).map (fun _ _ => (1:ℝ))
  · apply Measure.map_congr
    filter_upwards [rawPos c h] with r hr
    funext i
    simp [proportions, Fin.eq_zero i, (hr 0).ne']
  · simp [Measure.map_const]

theorem block [NeZero n] :
    MeasurePreserving (fun r => (total r, proportions r)) (raw c)
      ((chi (∑ i, c i)).prod (wt c)) := by
  refine ⟨(show Measurable (total (n := n)) by unfold total; fun_prop).prodMk measurable_proportions, ?_⟩
  by_cases hn : n = 1
  · subst n
    have : ∀ i, IsProbabilityMeasure (chi (c i)) := fun i => chi_prob (hc i)
    rw [singleton c hc, Fin.sum_univ_one, Measure.prod_dirac]
    have he : (raw c).map (fun r => r 0) = chi (c 0) :=
      (measurePreserving_piUnique (fun i => chi (c i))).map_eq
    conv_rhs => rw [← he, Measure.map_map (show Measurable (fun x : ℝ => (x, fun _ : Fin 1 => (1:ℝ))) by fun_prop) (measurable_pi_apply (0 : Fin 1))]
    apply Measure.map_congr
    filter_upwards [rawPos c hc] with r hr
    simp [total]
    funext i
    simp [proportions, Fin.eq_zero i, (hr 0).ne']
  let s : Spectrum n := {
    two_le := by have := NeZero.ne n; omega
    lam := fun i => i.val + (1:ℝ)
    pos := by intro; positivity
    ordered := by intro i j h; exact add_lt_add_left (by exact_mod_cast (show i.val < j.val from h)) _
    mult := c
    mult_pos := hc }
  let b := EuclideanSpace.basisFun (Index s) ℝ
  change (Measure.pi (fun i => chi (s.mult i))).map _ = _
  rw [← joint_law s b, Measure.map_map
    ((show Measurable (total (n := n)) by unfold total; fun_prop).prodMk measurable_proportions)
      (measurable_pi_iff.mpr (measurable_R s b))]
  exact X_W_law s b

theorem group [NeZero n] (d : E n) :
    MeasurePreserving (fun r => (total r, avg d r)) (raw c)
      ((chi (∑ i, c i)).prod (distLaw c d)) := by
  let := rawProb c hc
  have a : MeasurePreserving (mean d) (wt c) (distLaw c d) := ⟨by unfold mean; fun_prop,rfl⟩
  let := chi_prob (Finset.sum_pos (s := Finset.univ) (fun i _ => hc i) Finset.univ_nonempty)
  have : IsProbabilityMeasure (wt c) := dirichlet_prob _ (fun i => by have := hc i; positivity)
  exact ((MeasurePreserving.id _).prod a).comp (block c hc)
omit hc

private theorem shuffle (a b c d : Measure ℝ) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun p : (ℝ × ℝ) × ℝ × ℝ => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h := (measurePreserving_prodAssoc c b d).comp
    (((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)).comp
      ((measurePreserving_prodAssoc b c d).symm _))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm _).comp
    (((MeasurePreserving.id a).prod h).comp (measurePreserving_prodAssoc a b (c.prod d)))

def pdf (a b t : ℝ) := Gamma (a+b)/(Gamma a*Gamma b) * (t^(a-1)*(1-t)^(b-1))
def betaLaw (a b : ℝ) := (volume.restrict (Ioo (0:ℝ) 1)).withDensity
  (fun t => ENNReal.ofReal (pdf a b t))

theorem betaProjection {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (dirichlet ![b,a]).map (fun w => w 1) = betaLaw a b := by
  have hp : ∀ i, 0 < (![b,a] : E 2) i := by intro i; fin_cases i <;> simp [ha,hb]
  have mw : Measurable (Simplex.weights (n := 1)) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp [Simplex.weights] <;> fun_prop
  rw [dirichlet_density _ hp, Measure.map_map (measurable_pi_apply _) mw]
  have he : MeasurePreserving (fun u : E 1 => u 0) volume volume :=
    volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have eq : (simplex (n := 1)) = (fun u : E 1 => u 0) ⁻¹' Ioo (0:ℝ) 1 := by
    ext u
    simp [simplex, Simplex.weights, Fin.forall_fin_succ, sub_pos]; tauto
  have ed : Simplex.density ![b,a] = fun u : E 1 => pdf a b (u 0) := by
    funext u
    simp [Simplex.density, pdf, Simplex.weights, Fin.sum_univ_two, Fin.prod_univ_two, add_comm, mul_comm]
  ext s hs
  rw [Measure.map_apply ((measurable_pi_apply _).comp mw) hs, betaLaw,
    withDensity_apply _ hs, withDensity_apply _ (((measurable_pi_apply _).comp mw) hs), eq, ed]
  have h := (he.restrict_preimage (s := Ioo 0 1) measurableSet_Ioo).restrict_preimage hs
  rw [← h.map_eq, lintegral_map (show Measurable (fun t => ENNReal.ofReal (pdf a b t)) by unfold pdf; fun_prop) he.measurable]
  rfl

def ratio (p : ℝ × ℝ) := p.1 / (p.1 + p.2)
theorem betaRatio {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    MeasurePreserving ratio ((chi i).prod (chi j)) (betaLaw (i/2) (j/2)) := by
  let f : Fin 2 → ℕ := ![j,i]
  have hf : ∀ l, 0 < f l := by intro l; fin_cases l <;> simp [f,hi,hj]
  let inst : ∀ l, IsProbabilityMeasure (chi (f l)) := fun l => chi_prob (hf l)
  have := chi_prob hi
  have := chi_prob hj
  have a : MeasurePreserving (fun r : E 2 => (r 1,r 0)) (raw f) ((chi i).prod (chi j)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinTwo (fun l => chi (f l)))
  have h : Measurable ratio := by unfold ratio; fun_prop
  refine ⟨h, ?_⟩
  rw [← a.map_eq, Measure.map_map h a.measurable, ← betaProjection (by positivity) (by positivity)]
  have he : dirichlet ![(j:ℝ)/2,(i:ℝ)/2] = wt f := by
    unfold wt; congr 1; funext l; fin_cases l <;> simp [f]
  rw [he, ← wtLaw f hf, Measure.map_map (measurable_pi_apply _) measurable_proportions]
  congr 1
  funext r
  simp [ratio, proportions, Fin.sum_univ_two, add_comm]

def param (c : Fin n → ℕ) : ℝ := (↑(∑ i, c i) : ℝ)/2
def triple (d : E n) (e : E m) (p : E n × E m) :=
  (ratio (total p.1,total p.2), avg d p.1, avg e p.2)

theorem distProb (d : E n) (h : ∀ i, 0 < c i) : IsProbabilityMeasure (distLaw c d) := by
  have : IsProbabilityMeasure (wt c) := dirichlet_prob _ (fun i => by have := h i; positivity)
  exact (Measure.isProbabilityMeasure_map_iff (show Measurable (mean d) by unfold mean; fun_prop).aemeasurable).mpr inferInstance

theorem independent [NeZero n] [NeZero m] (l : Fin m → ℕ)
    (h : ∀ i, 0 < c i) (hl : ∀ i, 0 < l i) (d : E n) (e : E m) :
    MeasurePreserving (triple d e) ((raw c).prod (raw l))
      ((betaLaw (param c) (param l)).prod ((distLaw c d).prod (distLaw l e))) := by
  have a := rawProb c h
  have b := rawProb l hl
  have u := distProb c d h
  have v := distProb l e hl
  have i := Finset.sum_pos (s := Finset.univ) (fun i _ => h i) Finset.univ_nonempty
  have j := Finset.sum_pos (s := Finset.univ) (fun i _ => hl i) Finset.univ_nonempty
  have r := chi_prob i
  have s := chi_prob j
  exact ((betaRatio i j).prod (MeasurePreserving.id _)).comp
    ((shuffle _ _ _ _).comp ((group c h d).prod (group l hl e)))

def split (f : Fin n ⊕ Fin m ≃ Fin k) (r : E k) : E n × E m :=
  (fun i => r (f (.inl i)), fun i => r (f (.inr i)))

theorem splitLaw (s : Spectrum k) (f : Fin n ⊕ Fin m ≃ Fin k) :
    MeasurePreserving (split f) (raw s.mult)
      ((raw (fun i => s.mult (f (.inl i)))).prod (raw (fun i => s.mult (f (.inr i))))) := by
  have : ∀ i, IsProbabilityMeasure (chi (s.mult i)) := fun i => chi_prob (s.mult_pos i)
  exact (measurePreserving_sumPiEquivProdPi (fun i => chi (s.mult (f i)))).comp
    ((measurePreserving_piCongrLeft (fun i => chi (s.mult i)) f).symm _)

theorem point (l : Fin 1 → ℕ) (hl : ∀ i, 0 < l i) (d : E 1) :
    distLaw l d = Measure.dirac (d 0) := by
  rw [distLaw, singleton l hl, Measure.map_dirac' (show Measurable (mean d) by unfold mean; fun_prop)]
  simp [mean]

theorem tp [NeZero n] {r : E n} (h : ∀ i, 0 < r i) : 0 < total r :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

theorem avg_eq (d r : E n) : avg d r = mean d r / total r := by
  simp [avg, mean, proportions, total, Finset.sum_div, mul_div_assoc]

theorem support [NeZero n] (h : ∀ i, 0 < c i) {d : E n} {u v : ℝ}
    (hd : ∀ i, u < d i ∧ d i < v) : ∀ᵐ x ∂distLaw c d, x ∈ Ioo u v := by
  rw [distLaw, ← wtLaw c h, Measure.map_map (show Measurable (mean d) by unfold mean; fun_prop)
    measurable_proportions, ae_map_iff (p := fun x => x ∈ Ioo u v)
      ((show Measurable (mean d) by unfold mean; fun_prop).comp measurable_proportions).aemeasurable
      measurableSet_Ioo]
  filter_upwards [rawPos c h] with r hr
  change avg d r ∈ Ioo u v
  rw [avg_eq, mem_Ioo, lt_div_iff₀ (tp hr), div_lt_iff₀ (tp hr)]
  unfold total mean
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => mul_lt_mul_of_pos_right (hd i).1 (hr i)),
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => mul_lt_mul_of_pos_right (hd i).2 (hr i))⟩

def up (s : Spectrum k) (f : Fin n ⊕ Fin m ≃ Fin k) (z : ℝ) : E n :=
  fun i => s.lam (f (.inl i)) - z
def dn (s : Spectrum k) (f : Fin n ⊕ Fin m ≃ Fin k) (z : ℝ) : E m :=
  fun i => z - s.lam (f (.inr i))
def S (z A B t : ℝ) := z+t*A-(1-t)*B
def cut (A B : ℝ) := B/(A+B)

theorem switch {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (z t : ℝ) :
    cut A B ∈ Ioo (0:ℝ) 1 ∧ (S z A B t ≤ z ↔ t ≤ cut A B) := by
  unfold cut S
  rw [le_div_iff₀ (by positivity : 0 < A+B)]
  exact ⟨⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩,
    by constructor <;> intro h <;> linarith⟩

theorem direction [NeZero n] [NeZero m] (s : Spectrum k) (f : Fin n ⊕ Fin m ≃ Fin k)
    (z : ℝ) (r : E k) (hr : ∀ i, 0 < r i) :
    let p := split f r
    Z s (proportions r) = S z (avg (up s f z) p.1) (avg (dn s f z) p.2)
      (ratio (total p.1,total p.2)) := by
  let p := split f r
  have h₁ := tp (r := p.1) (fun i => hr _)
  have h₂ := tp (r := p.2) (fun i => hr _)
  have he : total r = total p.1 + total p.2 := by
    unfold total
    rw [← f.sum_comp r, Fintype.sum_sum_type]
    rfl
  have eq : mean s.lam r = mean (up s f z) p.1 + z*total p.1 +
      (z*total p.2 - mean (dn s f z) p.2) := by
    unfold mean total
    rw [← f.sum_comp (fun i => s.lam i*r i), Fintype.sum_sum_type,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [up,dn,p,split] <;> ring
  change avg s.lam r = S z (avg (up s f z) p.1) (avg (dn s f z) p.2) (ratio (total p.1,total p.2))
  rw [avg_eq, avg_eq, avg_eq, eq, he, S, ratio]
  field_simp
  ring

def angle (u : ℝ) := arcsin (√u)
def sqSin (x : ℝ) := sin x ^ 2

theorem angular {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (g : ℝ → ℝ) :
    (∫ t in Ioo u 1, g t) =
      ∫ x in Ioo (angle u) (π/2), (2*sin x*cos x)*g (sqSin x) := by
  have a : 0 ≤ angle u := arcsin_nonneg.mpr (sqrt_nonneg _)
  have b : angle u ≤ π/2 := arcsin_le_pi_div_two _
  have h : StrictMonoOn sqSin (Icc (angle u) (π/2)) := by
    intro x hx y hy hxy
    have e := strictMonoOn_sin (a := x) (b := y)
      ⟨by linarith [hx.1, pi_pos],hx.2⟩ ⟨by linarith [hy.1, pi_pos],hy.2⟩ hxy
    exact pow_lt_pow_left₀ e (sin_nonneg_of_nonneg_of_le_pi (a.trans hx.1)
      (by linarith [hx.2,pi_pos])) (by decide : (2:ℕ) ≠ 0)
  have im := ContinuousOn.image_Ioo_of_strictMonoOn b
    (show ContinuousOn sqSin _ by unfold sqSin; fun_prop) h
  have e : sqSin (angle u) = u := by
    rw [sqSin, angle, sin_arcsin (by linarith [sqrt_nonneg u])
      (by rw [sqrt_le_iff]; constructor <;> linarith [hu.2]), sq_sqrt hu.1.le]
  rw [e, show sqSin (π/2) = 1 by simp [sqSin]] at im
  rw [← im]
  apply integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (f' := fun x => 2*sin x*cos x) _ (h.monotoneOn.mono Ioo_subset_Icc_self)
  intro x _
  exact (show HasDerivAt sqSin (2*sin x*cos x) x by
    simpa [sqSin] using! (hasDerivAt_sin x).pow 2).hasDerivWithinAt

theorem betaTail {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1)
    (g : ℝ → ℝ) :
    (∫ t in Ioi u, g t ∂betaLaw a b) =
      ∫ x in Ioo (angle u) (π/2), (2*sin x*cos x)*(pdf a b (sqSin x)*g (sqSin x)) := by
  rw [← angular hu (fun t => pdf a b t*g t),
    betaLaw, restrict_withDensity measurableSet_Ioi, integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun t => ENNReal.ofReal (pdf a b t)) by unfold pdf; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [Measure.restrict_restrict measurableSet_Ioi,
    show Ioi u ∩ Ioo 0 1 = Ioo u 1 by ext t; simp; grind]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' := hu.1.trans ht.1
  have h1 := sub_pos.mpr ht.2
  have h : 0 ≤ pdf a b t := by
    unfold pdf
    have := Gamma_pos_of_pos ha
    have := Gamma_pos_of_pos hb
    have := Gamma_pos_of_pos (add_pos ha hb)
    positivity
  simp only [ENNReal.toReal_ofReal h, smul_eq_mul]

def cdf (N : ℕ) (x : ℝ) := (chi N).real (Iic x)
def kernel (N : ℕ) (x y z : ℝ) (p : ℝ × ℝ × ℝ) :=
  cdf N (min x (y/S z p.2.1 p.2.2 p.1))
def answer (N : ℕ) (x y a b A B : ℝ) :=
  (betaLaw a b).real (Iic (cut A B)) * cdf N x +
    ∫ v in Ioo (angle (cut A B)) (π/2), (2*sin v*cos v)*
      (pdf a b (sqSin v) * cdf N (y/S (y/x) A B (sqSin v)))

theorem conditional {N : ℕ} {x y A B a b : ℝ} (hx : 0 < x)
    (hA : 0 < A) (hB : B ∈ Ioo (0:ℝ) (y/x)) (ha : 0 < a) (hb : 0 < b)
    (hi : Integrable (fun t => kernel N x y (y/x) (t,A,B)) (betaLaw a b)) :
    (∫ t, kernel N x y (y/x) (t,A,B) ∂betaLaw a b) = answer N x y a b A B := by
  have ht : ∀ᵐ t ∂betaLaw a b, t ∈ Ioo (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have pos (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) : 0 < S (y/x) A B t := by
    unfold S; nlinarith [h.1,hB.1,hB.2]
  have hs := switch hA hB.1 (y/x)
  rw [← integral_add_compl (measurableSet_Iic (a := cut A B)) hi, compl_Iic, answer]
  congr 1
  · trans ∫ _ in Iic (cut A B), cdf N x ∂betaLaw a b
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem measurableSet_Iic] with t h h'
      have e := (hs t).2.mpr h'
      rw [kernel, min_eq_left ((le_div_iff₀ (pos t h)).2 (by linarith [(le_div_iff₀ hx).mp e]))]
    · simp [smul_eq_mul]
  · rw [← betaTail ha hb (hs 0).1 (fun t => cdf N (y/S (y/x) A B t))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem measurableSet_Ioi] with t h h'
    have e := lt_of_not_ge (mt (hs t).2.mp (not_le.mpr h'))
    rw [kernel, min_eq_right ((div_le_iff₀ (pos t h)).2 (by linarith [(div_lt_iff₀ hx).mp e]))]

theorem param_pos [NeZero n] (h : ∀ i, 0 < c i) : 0 < param c := by
  have := Finset.sum_pos (s := Finset.univ) (fun i _ => h i) Finset.univ_nonempty
  unfold param; positivity

theorem betaProb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaLaw a b) := by
  have hp : ∀ i, 0 < (![b,a] : E 2) i := by intro i; fin_cases i <;> simp [ha,hb]
  have := dirichlet_prob _ hp
  rw [← betaProjection ha hb]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance

theorem cdf_meas {N : ℕ} (hn : 0 < N) : Measurable (cdf N) := by
  have := chi_prob hn
  exact (show Monotone (cdf N) from fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)).measurable

theorem formula [NeZero n] [NeZero m] (s : Spectrum k)
    (b : OrthonormalBasis (Index s) ℝ (Space s))
    (f : Fin n ⊕ Fin m ≃ Fin k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : ∀ i, y/x < s.lam (f (.inl i))) (hd : ∀ i, s.lam (f (.inr i)) < y/x) :
    let c := fun i => s.mult (f (.inl i))
    let l := fun i => s.mult (f (.inr i))
    let d := up s f (y/x)
    let e := dn s f (y/x)
    F s b x y = ∫ p, answer s.n x y (param c) (param l) p.1 p.2
      ∂(distLaw c d).prod (distLaw l e) := by
  intro c l d e
  have h : ∀ i, 0 < c i := fun i => s.mult_pos _
  have j : ∀ i, 0 < l i := fun i => s.mult_pos _
  have ha := param_pos c h
  have hb := param_pos l j
  have bp := betaProb ha hb
  have ap := distProb c d h
  have dp := distProb l e j
  have cp := chi_prob (n_pos s)
  let g := fun z => cdf s.n (min x (y/z))
  have gm : Measurable g := (cdf_meas (n_pos s)).comp (show Measurable (fun z => min x (y/z)) by fun_prop)
  let K := kernel s.n x y (y/x)
  have km : Measurable K := gm.comp (show Measurable (fun p : ℝ × ℝ × ℝ =>
    S (y/x) p.2.1 p.2.2 p.1) by unfold S; fun_prop)
  have law := (independent c l h j d e).comp (splitLaw s f)
  let μ := (distLaw c d).prod (distLaw l e)
  have ki : Integrable K ((betaLaw (param c) (param l)).prod μ) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) km.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K p from measureReal_nonneg)]
      exact measureReal_le_one
  trans ∫ p, K p ∂(betaLaw (param c) (param l)).prod μ
  · erw [Direction.F_integral, Direction.total_pairing s gm]
    change (∫ w, g (Z s w) ∂wt s.mult) = _
    unfold μ
    erw [← wtLaw s.mult s.mult_pos, integral_map measurable_proportions.aemeasurable
      (gm.comp (measurable_Z s)).aestronglyMeasurable, ← law.map_eq,
      integral_map law.measurable.aemeasurable km.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [rawPos s.mult s.mult_pos] with r hr
    exact congrArg g (direction s f (y/x) r hr)
  rw [integral_prod_symm _ ki]
  have hA := support c h (d := d) (u := 0) (v := (∑ i, s.lam i)) (fun i =>
    ⟨sub_pos.mpr (hu i), by
      have hle := Finset.single_le_sum (f := s.lam) (fun i _ => (s.pos i).le)
        (Finset.mem_univ (f (.inl i)))
      exact (sub_lt_self _ (div_pos hy hx)).trans_le hle⟩)
  have hB := support l j (d := e) (u := 0) (v := y/x) (fun i =>
    ⟨sub_pos.mpr (hd i), sub_lt_self _ (s.pos _)⟩)
  apply integral_congr_ae
  filter_upwards [ki.prod_left_ae, Measure.quasiMeasurePreserving_fst.ae hA,
    Measure.quasiMeasurePreserving_snd.ae hB] with p hp hu' hd'
  exact conditional hx hu'.1 hd' ha hb hp


theorem cdf_gamma (N : ℕ) (x : ℝ) :
    cdf N x = (gammaMeasure (N/2) 1).real (Iic (x/2)) := by
  have h := gamma_unit_rate (N/2) (by norm_num : (0:ℝ) < 1/2)
  rw [cdf, chi, measureReal_def, measureReal_def, ← h.map_eq,
    Measure.map_apply h.measurable measurableSet_Iic]
  have e : (fun u : ℝ => 1/2*u) ⁻¹' Iic (x/2) = Iic x := by
    ext u
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro a <;> linarith
  rw [e]

theorem param_sum : param c = ∑ i, (c i : ℝ)/2 := by
  simp [param, ← Finset.sum_div]

theorem upper_mass (f : Fin n ⊕ Fin m ≃ Fin k) (r : E k) :
    ratio (total (split f r).1,total (split f r).2) =
      ∑ i, proportions r (f (.inl i)) := by
  unfold ratio proportions
  rw [← Finset.sum_div, ← f.sum_comp r, Fintype.sum_sum_type]
  rfl

end HGM.BetaSplit
