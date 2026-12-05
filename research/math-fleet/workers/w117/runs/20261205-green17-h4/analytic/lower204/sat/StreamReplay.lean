import PackedRup
import Init.System.IO

/-! Stream the retained LRAT through the same signed-mask propagation function as the kernel theorem. -/
namespace Green17PackedRun
open Green17PackedRup

private def ints (s : String) : IO (List Int) :=
  ((s.trimAscii.toString.splitOn " ").filter (fun word => !word.isEmpty)).mapM fun word =>
    match word.toInt? with
    | some v => pure v
    | none => throw (IO.userError "bad integer")

private def mask (xs : List Int) : Nat :=
  xs.foldl (fun (m : Nat) (z : Int) => m ||| (1 <<< (2*(z.natAbs-1)+(if z>0 then 1 else 0)))) 0

private def initial (path : System.FilePath) : IO (Array (Option Nat)) := do
  let stream ← IO.FS.Handle.mk path .read
  let header ← stream.getLine
  unless header.trimAscii.toString == "p cnf 7380 32414" do throw (IO.userError "unexpected header")
  let mut db : Array (Option Nat) := Array.replicate 211486 none
  for i in [1:32415] do
    let values ← ints (←stream.getLine)
    unless values.getLast? == some 0 do throw (IO.userError "unterminated initial clause")
    db := db.setIfInBounds i (some (mask values.dropLast))
  return db

def verify (input proof : System.FilePath) (limit : Nat) : IO Unit := do
  let mut db ← initial input
  let stream ← IO.FS.Handle.mk proof .read
  let mut steps := 0
  let mut total := 0
  let mut last := 0
  let mut empty := false
  let start ← IO.monoMsNow
  repeat
    if steps==limit then break
    let line ← stream.getLine
    if line.isEmpty then break
    let values ← ints line
    let some id := values.head? | throw (IO.userError "missing step ID")
    let rs := values.tail
    let target := mask (rs.takeWhile (· != 0))
    let trail := (rs.dropWhile (· != 0)).drop 1
    unless trail.getLast? == some 0 do throw (IO.userError "unterminated hints")
    let idx := id.natAbs
    unless id>0 && idx>last && idx<db.size && !empty do throw (IO.userError "invalid step order")
    let hs := trail.dropLast
    let rows ← hs.mapM fun h => do
      unless h>0 && h.natAbs<idx do throw (IO.userError "noncausal hint")
      let some (some row) := db[h.natAbs]? | throw (IO.userError "unknown input")
      return row
    unless run target rows do throw (IO.userError s!"RUP failed at {idx}")
    db := db.setIfInBounds idx (some target)
    total := total+hs.length
    steps := steps+1
    last := idx
    empty := target==0
  let elapsed := (←IO.monoMsNow)-start
  IO.println s!"steps={steps} hints={total} last={last} empty={empty} elapsed_ms={elapsed}"
  if limit≥128696 then
    unless steps==128696 && total==6224381 && last==211485 && empty do
      throw (IO.userError "terminal counters disagree")
end Green17PackedRun

def main (args : List String) : IO Unit := do
  match args with
  | [cnf,proof,limit] =>
    let some n := limit.toNat? | throw (IO.userError "invalid limit")
    Green17PackedRun.verify cnf proof n
  | _ => throw (IO.userError "expected CNF LRAT and step limit")
