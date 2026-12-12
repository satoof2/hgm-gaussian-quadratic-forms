module
public import HGM.Examples.ThreeCdf
public import HGM.Examples.ThreeElliptic

@[expose] public section
noncomputable section
open Set HGM.Normal HGM.Normal.Direction
namespace HGM.Examples.Three

variable (s : Spectrum 3) (b : OrthonormalBasis (Index s) ℝ (Space s))

/-- The four fixed-y equations at x, with branch coordinate R and velocity v. -/
def FixedYSystem (x y d L : ℝ) (R : ℝ → ℝ) (v : ℝ) : Prop :=
  let m := param d L (R x)
  let w := dm d L (R x) v / (2*m)
  HasDerivAt (fun t => F s b t y) (U s y x) x ∧
  HasDerivAt (U s y) (h x * U s y x + dz y x * V d L R x) x ∧
  HasDerivAt (V d L R) (k x L (R x) v * V d L R x +
    w*(J E d L R x/(1-m)-V d L R x)) x ∧
  HasDerivAt (J E d L R) (k x L (R x) v * J E d L R x +
    w*(J E d L R x-V d L R x)) x

variable {x y : ℝ}

theorem system_lower (hn : s.n = 3) (hx : 0 < x) (hz : y/x ∈ Ioo (s.lam 0) (s.lam 1)) :
    FixedYSystem s b x y (s.lam 1-s.lam 0) (s.lam 2-s.lam 0)
      (fun t => y/t-s.lam 0) (dz y x) := by
  obtain ⟨hf, hu⟩ := FU_lower s b hn hx hz
  exact ⟨hf, hu, VJ_diff_elliptic hx (sub_pos.mpr hz.1) (sub_lt_sub_right hz.2 _)
    (sub_lt_sub_right (s.ordered (show (1:Fin 3) < 2 by decide)) _)
    (branches hx (s.lam 0) (s.lam 2) y).1⟩

theorem system_upper (hn : s.n = 3) (hx : 0 < x) (hz : y/x ∈ Ioo (s.lam 1) (s.lam 2)) :
    FixedYSystem s b x y (s.lam 2-s.lam 1) (s.lam 2-s.lam 0)
      (fun t => s.lam 2-y/t) (-dz y x) := by
  obtain ⟨hf, hu⟩ := FU_upper s b hn hx hz
  exact ⟨hf, hu, VJ_diff_elliptic hx (sub_pos.mpr hz.2) (sub_lt_sub_left hz.1 _)
    (sub_lt_sub_left (s.ordered (show (0:Fin 3) < 1 by decide)) _)
    (branches hx (s.lam 0) (s.lam 2) y).2⟩

end HGM.Examples.Three
