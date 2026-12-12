module

public import HGM.Regularity

@[expose] public section
set_option maxHeartbeats 1000000


namespace HGM.Normal

/-- The reduced 3k-component system for Gaussian moments inside a spectral gap. -/
theorem normal_reduced {r : ℕ} {s : Spectrum (r+1)} {gap : Gap (r+1)}
    (b : OrthonormalBasis (Index s) ℝ (Space s)) {x y : ℝ}
    (p : (x,y) ∈ region s gap) :
    ReducedSystem s x y (fun t u => reduce ((moments s b).state t u)) :=
  reduced_of_regularity p (partials_on b gap) (ibp_on b gap) (mixedT b p) (scaling b p)

end HGM.Normal
