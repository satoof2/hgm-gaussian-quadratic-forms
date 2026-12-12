import HGM
import Lean.Util.CollectAxioms

/- Check all compiled HGM declarations, including private lemmas and generated helpers. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut count := 0
  let mut hidden := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot != `HGM || mod == `HGM then continue
    modules := modules + 1
    for decl in data.constNames do
      count := count + 1
      if isPrivateName decl then hidden := hidden + 1
      for ax in ← collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{mod}: {decl} depends on {ax}"
  if hidden == 0 then throwError "Missing private declarations"
  IO.println s!"{modules} modules, {count} declarations ({hidden} private) passed"

-- Verify the public names cited in the paper.
#check HGM.Normal.Spectral.matrixCDF_eq
#check HGM.Normal.normal_reduced
#check HGM.Normal.analytic_U
#check HGM.flatness
#check HGM.Transport.Formal.curvature_zero
#check HGM.Transport.Path.path_independent
#check HGM.Fourier.theorem3
#check HGM.Fourier.initialState_restore
#check HGM.Fourier.corollary3
#check HGM.Connection.Crossing.fourier_connection
#check HGM.Connection.Frobenius.freedom
#check HGM.Connection.Stability.corollary4
#check HGM.T5.DimensionBridge.theorem5_one_via_oaku
#check HGM.T5.DimensionBridge.corollary5_via_oaku
#check HGM.T5.CyclicBridge.rank_bound
#check HGM.Transport.FiniteSpan.normal_bound
#check HGM.Transport.reduction
#check HGM.P1.propagator_bound
#check HGM.P1.IsPropagator.lower_le_sigmaMax
#check HGM.P1.safe_interval
#check HGM.Examples.Three.system_lower
#check HGM.Examples.Three.system_upper
#check HGM.Reference.BivariateInversion.model_cdf
#check HGM.Reference.DirectionReference.zero_density
#check HGM.Reference.DirectionReference.density_formula
