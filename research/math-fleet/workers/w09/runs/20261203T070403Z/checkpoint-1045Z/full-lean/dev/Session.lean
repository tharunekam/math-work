import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Frontend

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let opts ← getOptions
  let path : System.FilePath := "/workspace/scratch/2e5e7e862e5e/mo121687/full-lean/dev"
  liftIO <| do
    let mut prev := ""
    IO.FS.writeFile (path / "ready") "ready"
    for _ in [:18000] do
      if ← (path / "stop").pathExists then break
      let id ← IO.FS.readFile (path / "version")
      if prev != id then
        prev := id
        let src ← IO.FS.readFile (path / "Input.lean")
        let (_, msgs) ← Lean.Elab.process src env opts (some "Input.lean")
        let mut log := ""
        for msg in msgs.toList do
          log := log ++ (← msg.toString) ++ "\n"
        IO.FS.writeFile (path / "diagnostics") log
        IO.FS.writeFile (path / "complete") id
      IO.sleep 500
