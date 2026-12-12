module

public import HGM.T5.Annihilators
public import HGM.Fourier.InitialState
public import HGM.Connection.ProbabilityExtension

@[expose] public section

/-! Two links between the statements in the manuscript and their component proofs. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace HGM.T5.GA
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] {q : E → P} (h : ContDiff ℝ ∞ q)

include h in
/-- Both threshold faces are null in the joint variables, including their intersection. -/
theorem faces_null : ∀ᵐ z : A E, z.1.1 ≠ (q z.2).1 ∧ z.1.2 ≠ (q z.2).2 := by
  have hm : MeasurableSet {z : A E | z.1.1 ≠ (q z.2).1 ∧ z.1.2 ≠ (q z.2).2} :=
    (measurableSet_eq_fun measurable_fst.fst (h.continuous.measurable.comp measurable_snd).fst).compl.inter
      (measurableSet_eq_fun measurable_fst.snd (h.continuous.measurable.comp measurable_snd).snd).compl
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm (p := fun t : P => fun w : E =>
    t.1 ≠ (q w).1 ∧ t.2 ≠ (q w).2) hm).mpr
  refine ae_of_all _ fun w => ?_
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    (measurableSet_eq_fun measurable_snd measurable_const).compl)).mpr
  exact (volume.ae_ne (q w).1).mono fun x hx =>
    (volume.ae_ne (q w).2).mono fun y hy => ⟨hx,hy⟩

/-- Changing either Heaviside convention on the faces preserves the regular distribution. -/
theorem regular_of_off_faces (g : A E → ℂ)
    (agree : ∀ z, z.1.1 ≠ (q z.2).1 → z.1.2 ≠ (q z.2).2 → g z = density q z) :
    ∃ hg : LocallyIntegrable g volume, regular hg = u h := by
  have e : g =ᵐ[volume] density q := (faces_null h).mono fun z hz => agree z hz.1 hz.2
  have hg := (local_u h).congr e.symm
  exact ⟨hg, (regular_eq_iff hg (local_u h)).mpr e⟩

end HGM.T5.GA

namespace HGM.Connection.Crossing
open Normal
variable {r : ℕ} (s : Spectrum (r+1)) (b : OrthonormalBasis (Index s) ℝ (Space s))

def fourierInput (x : ℝ) (j : Fin (r+1)) (t : ℝ) : Vec (r+1) := fun i =>
  restore s x (y s x j t) (Fourier.initialState s x (y s x j t)) (.M i)

/-- The T3 reconstruction supplies the forcing term on both sides of the T4 crossing. -/
theorem fourier_connection (j : Fin (r+1)) {x a d c : ℝ}
    (hx : 0 < x) (h : Window s x j a d) (hc : c ∈ Icc a d) :
    ∃ P Q, Frame a d c (C0 s x j) P Q ∧
      EqOn (W s b x j) (extend c P Q (fun t => D0 s x (fourierInput s x j t))
        (W s b x j c)) (Icc a d) := by
  obtain ⟨P,Q,e⟩ := frame_exists (C0_cont s j h.pos) hc
  refine ⟨P,Q,e,probability_connection s b j hx h hc e ?_⟩
  intro t ht hn
  obtain ⟨g,hg⟩ := h.gaps t ht hn
  funext i
  unfold fourierInput
  rw [Fourier.initialState_restore s b hg]
  rfl

end HGM.Connection.Crossing
