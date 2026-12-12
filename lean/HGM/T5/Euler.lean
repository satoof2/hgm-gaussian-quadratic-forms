module

public import HGM.T5.Weights
public import HGM.Scaling

@[expose] public section
set_option maxHeartbeats 1000000


/-! Euler identities for the global weighted distributions, before localization. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace HGM.T5.Euler
open _root_.HGM.T5.Weights

variable {k : ℕ} (s : Spectrum k) (b : OrthonormalBasis (Normal.Index s) ℝ (Normal.Space s))

def A : ℂ := (s.n : ℂ) / 2

theorem A_sum : A s = ∑ i, (s.mult i : ℂ) / 2 := by
  simp only [A, Spectrum.n, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

abbrev tx := T5.M (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff
abbrev ty := T5.M (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff

def E₀ : T5.Dist Plane →ₗ[ℂ] T5.Dist Plane :=
  Xop.comp (weak ex) + Yop.comp (weak ey)

def testEuler (φ : Test Plane) := tx (D ex φ) + ty (D ey φ)

/-- Both coordinate derivatives contribute to the divergence. -/
theorem adjoint (U : T5.Dist Plane) (φ : Test Plane) :
    pair (E₀ U) φ = -pair U (testEuler φ) - 2 * pair U φ := by
  have hx : weak ex (Xop U) - Xop (weak ex U) = U := by
    rw [Xop, weyl]
    simp [ex]
  have hy : weak ey (Yop U) - Yop (weak ey U) = U := by
    rw [Yop, weyl]
    simp [ey]
  change pair (Xop (weak ex U)) φ + pair (Yop (weak ey U)) φ = _
  have flip {a b c : T5.Dist Plane} (e : a - b = c) : b = a - c := by
    subst c
    rw [sub_sub_cancel]
  rw [flip hx, flip hy]
  change (-U.val (tx (D ex φ)) - U.val φ) + (-U.val (ty (D ey φ)) - U.val φ) =
    -U.val (tx (D ex φ) + ty (D ey φ)) - 2 * U.val φ
  rw [map_add]
  ring

/-- Boundary term for the radial integration by parts with u(r) = r φ(r,rt). -/
theorem radial_boundary {φ : Plane → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (t : ℝ) :
    Tendsto (fun r => r^2 * ChiSq.density s.n r * φ (r,r*t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => r^2 * ChiSq.density s.n r * φ (r,r*t)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (hs.mul_left (f := Prod.fst)).exists_bound_of_continuous
    (continuous_fst.mul hc)
  have h := ChiSq.boundary (u := fun r => r * φ (r,r*t)) (C := C)
    (Normal.n_pos s) (fun r _ => hC (r,r*t))
  have e (r : ℝ) : r^2 * ChiSq.density s.n r * φ (r,r*t) =
      r * ChiSq.density s.n r * (r * φ (r,r*t)) := by ring
  simp_rw [e]
  exact h

/-- GC1 and the direction decomposition give the same pairing on real tests. -/
theorem direction_pair (i : Fin k) (φ : Test Plane) {a : Plane → ℝ}
    (ha : ∀ p, φ.val p = (a p : ℂ)) :
    pair (Weights.M s b i) φ = Complex.ofReal (∫ p, Normal.M s i p * a p) := by
  have hc : Continuous a := by
    have e : a = fun p => (φ.val p).re := by funext p; simp [ha]
    rw [e]
    exact Complex.continuous_re.comp (smooth φ).continuous
  obtain ⟨C,hC⟩ := (compact φ).exists_bound_of_continuous (smooth φ).continuous
  have hb (p) : ‖a p‖ ≤ C := by simpa [ha] using hC p
  rw [Weights.M_pair, Normal.M_pairing s b i hc.measurable hb, ← integral_complex_ofReal]
  simp only [ha, Complex.real_smul, Complex.ofReal_mul, point, law]

/-- Restricting the adjoint to a ray differentiates only its radial parameter. -/
theorem ray_adjoint (t r : ℝ) (φ : Test Plane) :
    (testEuler φ + (2 : ℂ) • φ).val (r,r*t) =
      (r : ℂ) * deriv (fun u : ℝ => φ.val (u,u*t)) r + 2 * φ.val (r,r*t) := by
  have h := ((smooth φ).differentiable (by simp) (r,r*t)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk ((hasDerivAt_id' r).mul_const t))
  have e : deriv (fun u : ℝ => φ.val (u,u*t)) r =
      fderiv ℝ φ.val (r,r*t) (ex + t • ey) := by
    have hv : ex + t • ey = ((1,1*t) : Plane) := by ext <;> simp [ex, ey]
    rw [hv]
    exact h.deriv
  change (r : ℂ) * fderiv ℝ φ.val (r,r*t) ex +
    ((r*t : ℝ) : ℂ) * fderiv ℝ φ.val (r,r*t) ey + 2 * φ.val (r,r*t) = _
  rw [e, map_add, map_smul, Complex.real_smul, Complex.ofReal_mul]
  ring

-- The doubled test expression from Normal.weak_scaling, including the divergence.
def scaleTest (φ : Test Plane) :=
  tx φ - ((s.n : ℂ) + 2) • φ - (2 : ℂ) • testEuler φ

theorem scaleTest_zero (i : Fin k) {a : Plane → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) :
    pair (Weights.M s b i) (scaleTest s (complexTest ha hs)) = 0 := by
  let h := fun p : Plane => (p.1 - s.n - 2) * a p -
    2 * (p.1 * Weak.D a ex p + p.2 * Weak.D a ey p)
  have val (p : Plane) : (scaleTest s (complexTest ha hs)).val p = (h p : ℂ) := by
    change (p.1 : ℂ) * (a p : ℂ) - ((s.n : ℂ) + 2) * (a p : ℂ) -
      2 * ((p.1 : ℂ) * (D ex (complexTest ha hs)).val p +
        (p.2 : ℂ) * (D ey (complexTest ha hs)).val p) = _
    rw [D_complexTest, D_complexTest]
    simp only [h, Weak.D, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  have hz : (∫ p, Normal.M s i p * h p) = 0 :=
    Normal.weak_scaling s i (ha.of_le (by simp)) hs
  rw [direction_pair s b i _ val, hz, Complex.ofReal_zero]

/-- Equation (9), valid also at the origin and along the eigenvalue rays. -/
theorem equation9 (i : Fin k) :
    E₀ (Weights.M s b i) =
      (A s - 1) • Weights.M s b i - (1 / 2 : ℂ) • Xop (Weights.M s b i) := by
  apply real_ext
  intro a ha hs
  let U := Weights.M s b i
  let φ := complexTest ha hs
  have hz : U.val (tx φ - ((s.n : ℂ) + 2) • φ - (2 : ℂ) • testEuler φ) = 0 :=
    scaleTest_zero s b i ha hs
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz
  rw [adjoint]
  change -U.val (testEuler φ) - 2 * U.val φ =
    ((s.n : ℂ) / 2 - 1) * U.val φ - 1 / 2 * U.val (tx φ)
  linear_combination hz / 2

/-- Equation (10) as a polynomial identity, with no division by λᵢx − y. -/
theorem equation10 (i : Fin k) :
    (s.lam i : ℂ) • Xop (weak ey (Weights.M s b i)) - Yop (weak ey (Weights.M s b i)) =
      ((s.mult i : ℂ) / 2) • (∑ j, Weights.M s b j) - (A s - 1) • Weights.M s b i := by
  have tr := congrArg Xop (transport s b i)
  rw [map_add, map_smul, map_sub, map_smul, map_smul, weight_xf] at tr
  calc
    _ = Xop (weak ex (Weights.M s b i)) +
        (s.lam i : ℂ) • Xop (weak ey (Weights.M s b i)) - E₀ (Weights.M s b i) := by
          simp only [E₀, LinearMap.add_apply, LinearMap.comp_apply]
          abel
    _ = _ := by rw [tr, equation9]; abel

end HGM.T5.Euler
