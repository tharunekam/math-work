import W19OutsideTriangle
import Lean
open Lean Elab Command

private partial def closeConsts (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then closeConsts env ns seen else
      let deps := (env.find? n).map (·.getUsedConstantsAsSet.toList) |>.getD []
      closeConsts env (deps ++ ns) (seen.insert n)

run_cmd do
  let env ← getEnv
  let seen := closeConsts env [`W19OutsideTriangle.outsideTriangle] {}
  let names := seen.toList.filter fun n => n.toString.contains "W19"
  let marked := names.filter fun n => n.toString.contains "W19FamilyReduction.Triangle" || n.toString.contains "W19ExactWord.ExactTriangle" || n.toString.contains "W19IndependentLateReplay."
  let controls := [`W19OutsideTriangle.post,`W19OutsideTermination.fromShared,`W19OutsideTriangle.beforePivot,`W19PositiveRightQuota.positiveOpening]
  unless controls.all seen.contains do throwError "proof traversal failed to reach positive controls {controls.filter fun n => !seen.contains n}"
  unless marked.isEmpty do throwError "matched {marked}"
  logInfo m!"full closure {seen.toList.length}, W19 constants {names.length}, reached all {controls.length} positive controls, marked Inside declarations {marked}"
