import Lean
import TotalMeasurement
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName == `TotalMeasurement then
        let ax ← collectAxioms n
        let safe := ax.all fun a => #[`propext,`Classical.choice,`Quot.sound].contains a
        let kind := match ci with
          | .thmInfo _ => "thm"
          | .defnInfo _ => "def"
          | .axiomInfo _ => "axiom"
          | _ => "other"
        IO.println s!"{modName}\t{kind}\t{n}\t{ax}"
        unless safe do throwError "Nonstandard axiom at {n}: {ax}"
