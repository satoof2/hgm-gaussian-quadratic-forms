module
public import HGM.T5.Euler

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HGM.T5.Euler
open HGM.T5.Weights

variable {k : ℕ} (s : Spectrum k) (i : Fin k)

/-- Coordinates are (radius, direction). The radial Jacobian is included. -/
def rayKernel (φ : Test Plane) (q : ℝ × ℝ) : ℂ :=
  ↑(q.1 * ChiSq.density s.n q.1 * Normal.g s i q.2) * φ.val (q.1, q.1 * q.2)

theorem rayKernel_measurable (φ : Test Plane) : Measurable (rayKernel s i φ) := by
  have hp : Measurable (ChiSq.density s.n) := ProbabilityTheory.measurable_gammaPDFReal _ _
  have hg := Normal.measurable_g s i
  have hφ := (smooth φ).continuous.measurable
  unfold rayKernel
  fun_prop

theorem rayKernel_integrable (φ : Test Plane) :
    Integrable (rayKernel s i φ) ((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨C,hC⟩ := (compact φ).exists_bound_of_continuous (smooth φ).continuous
  have h := ((ChiSq.integrable_weighted s.n).integrable.mul_prod (Normal.integrable_g s i)).ofReal (𝕜 := ℂ)
  refine (h.norm.mul_const C).mono' (rayKernel_measurable s i φ).aestronglyMeasurable ?_
  filter_upwards with q
  unfold rayKernel
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

/-- The radial derivative occurs only in the combination r ψ′ + 2 ψ. -/
theorem ray_adjoint_integrable (φ : Test Plane) :
    let F := fun q : ℝ × ℝ =>
      (↑(q.1 * ChiSq.density s.n q.1 * Normal.g s i q.2) : ℂ) *
        (q.1 * deriv (fun u : ℝ => φ.val (u,u*q.2)) q.1 + 2 * φ.val (q.1,q.1*q.2))
    Measurable F ∧ Integrable F ((volume.restrict (Ioi 0)).prod volume) := by
  dsimp only
  let ψ := testEuler φ + (2 : ℂ) • φ
  have e : rayKernel s i ψ = fun q : ℝ × ℝ =>
      (↑(q.1 * ChiSq.density s.n q.1 * Normal.g s i q.2) : ℂ) *
        (q.1 * deriv (fun u : ℝ => φ.val (u,u*q.2)) q.1 + 2 * φ.val (q.1,q.1*q.2)) := by
    funext q
    exact congrArg (_ * ·) (ray_adjoint q.2 q.1 φ)
  rw [← e]
  exact ⟨rayKernel_measurable s i ψ, rayKernel_integrable s i ψ⟩

variable (b : OrthonormalBasis (Normal.Index s) ℝ (Normal.Space s))

/-- Lift the real direction decomposition to arbitrary complex tests. -/
theorem pair_rayKernel (φ : Test Plane) :
    pair (Weights.M s b i) φ =
      ∫ q, rayKernel s i φ q ∂(volume.restrict (Ioi 0)).prod volume := by
  let part (l : ℂ →L[ℝ] ℝ) := complexTest (l.contDiff.comp (smooth φ))
    ((compact φ).comp_left (map_zero l))
  have eq (l : ℂ →L[ℝ] ℝ) : pair (Weights.M s b i) (part l) =
      ∫ q, rayKernel s i (part l) q ∂(volume.restrict (Ioi 0)).prod volume := by
    let a := fun p => l (φ.val p)
    have ha : Continuous a := l.continuous.comp (smooth φ).continuous
    obtain ⟨C,hC⟩ := ((compact φ).comp_left (map_zero l)).exists_bound_of_continuous ha
    rw [direction_pair s b i _ (a := a) (fun _ => rfl), Normal.M_rays s i ha.measurable hC,
      integral_prod _ (rayKernel_integrable s i (part l)), ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with r
    rw [← integral_const_mul, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    simp only [rayKernel, mul_assoc, Complex.ofReal_mul]
    rfl
  have e : φ = part Complex.reCLM + Complex.I • part Complex.imCLM := by
    apply Subtype.ext
    funext p
    change φ.val p = ((φ.val p).re : ℂ) + Complex.I * ((φ.val p).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have add (u v : Test Plane) : rayKernel s i (u + Complex.I • v) =
      fun q => rayKernel s i u q + Complex.I * rayKernel s i v q := by
    funext q
    change _ * (u.val _ + Complex.I * v.val _) = _
    unfold rayKernel
    ring
  rw [e, add, integral_add (rayKernel_integrable s i _) ((rayKernel_integrable s i _).const_mul _),
    integral_const_mul, ← eq, ← eq]
  simp only [pair, map_add, map_smul, smul_eq_mul]

/-- Manuscript lines 327–331, with direction t outside and radius r inside. -/
theorem direction_outer (φ : Test Plane) :
    pair (E₀ (Weights.M s b i)) φ =
      -(∫ t : ℝ, (Normal.g s i t : ℂ) * ∫ r in Ioi (0 : ℝ),
        (↑(r * ChiSq.density s.n r) : ℂ) *
          (r * deriv (fun u : ℝ => φ.val (u,u*t)) r + 2 * φ.val (r,r*t))) := by
  let ψ := testEuler φ + (2 : ℂ) • φ
  have h : pair (E₀ (Weights.M s b i)) φ = -pair (Weights.M s b i) ψ := by
    rw [adjoint]
    simp only [ψ, pair, map_add, map_smul, smul_eq_mul]
    ring
  rw [h, pair_rayKernel, integral_prod_symm _ (rayKernel_integrable s i ψ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [rayKernel, ψ, ray_adjoint, Complex.ofReal_mul]
  ring

end HGM.T5.Euler
