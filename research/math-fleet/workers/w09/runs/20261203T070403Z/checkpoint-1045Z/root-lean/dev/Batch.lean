import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import TopKernel
import Lean.Elab.Frontend

/-! Development batch only. The original source files must still be compiled
standalone before delivery; a failure stops all dependent checks. -/
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let opts ← getOptions
  liftIO <| do
    let base : System.FilePath := "/workspace/scratch/2e5e7e862e5e/mo121687/root-lean"
    let mut current := env
    IO.FS.writeFile (base / "dev" / "Batch.status") "running"
    for name in ["CertifiedChoose.lean","CoefficientKernel.lean","ThreeCoefficients.lean"] do
      let src ← IO.FS.readFile (base / name)
      IO.FS.writeFile (base / "dev" / ("captured-" ++ name)) src
      let body := String.intercalate "\n" (src.splitOn "\n" |>.filter fun s => !s.startsWith "import ")
      let (next,msgs) ← Lean.Elab.process body current opts (some name)
      let mut report := ""
      for msg in msgs.toList do
        report := report ++ (← msg.toString) ++ "\n"
      IO.FS.writeFile (base / "dev" / (name ++ ".diagnostics")) report
      if msgs.hasErrors then
        IO.FS.writeFile (base / "dev" / "Batch.status") ("error:" ++ name)
        throw (IO.userError ("Development batch has errors in " ++ name))
      current := next
      IO.FS.writeFile (base / "dev" / "Batch.status") ("passed:" ++ name)
    IO.FS.writeFile (base / "dev" / "Batch.status") "complete"
