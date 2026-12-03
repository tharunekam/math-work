import ScalarBase
import Mathlib.Algebra.Polynomial.Homogenize
import Lean.Elab.Frontend

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let opts ← getOptions
  let base : System.FilePath := "/workspace/scratch/2e5e7e862e5e/mo121687/scalar-lean"
  liftIO <| do
    let mut seen := ""
    IO.FS.writeFile (base / "hom-dev.ready") "ready"
    for _ in [:10000] do
      if ← (base / "hom-dev.stop").pathExists then break
      let version ← IO.FS.readFile (base / "hom-dev.version")
      if version != seen then
        seen := version
        let src ← IO.FS.readFile (base / "HomBody.lean")
        let (_, msgs) ← Lean.Elab.process src env opts (some "HomBody.lean")
        let mut log := ""
        for msg in msgs.toList do
          log := log ++ (← msg.toString) ++ "\n"
        IO.FS.writeFile (base / "hom-dev.log") log
        IO.FS.writeFile (base / "hom-dev.complete") version
        if !msgs.hasErrors then break
      IO.sleep 1000
