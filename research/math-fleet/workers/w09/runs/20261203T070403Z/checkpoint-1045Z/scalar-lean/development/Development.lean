import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Frontend

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let opts ← getOptions
  let base : System.FilePath := "/workspace/scratch/2e5e7e862e5e/mo121687/scalar-lean"
  liftIO <| do
    let mut seen := ""
    IO.FS.writeFile (base / "dev.ready") "ready"
    for _ in [:10000] do
      if ← (base / "dev.stop").pathExists then break
      let version ← IO.FS.readFile (base / "dev.version")
      if version != seen then
        seen := version
        let src ← IO.FS.readFile (base / "Combined.lean")
        let (_, msgs) ← Lean.Elab.process src env opts (some "Combined.lean")
        let mut log := ""
        for msg in msgs.toList do
          log := log ++ (← msg.toString) ++ "\n"
        IO.FS.writeFile (base / "dev.log") log
        IO.FS.writeFile (base / "dev.complete") version
      IO.sleep 1000
