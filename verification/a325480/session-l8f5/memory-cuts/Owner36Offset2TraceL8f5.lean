import Owner36Adaptive25G00Data
import Owner36LookupBlocks
import Lean.Data.Json

/-!
Candidate trace only for the unchanged original seed-25 offset-2 word.
The evaluator calls the original private projection and original checkUnder
on each complete valid child in its original order. Its JSON is untrusted
proof-search input: every generated equality must later pass the native
kernel. No theorem or certificate acceptance is asserted by this module.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace A325480Modular.AnchorCertificate.Offset2TraceL8f5

open A325480Modular.Cert Lean
open private A325480Modular.AnchorCertificate.projected
  A325480Modular.AnchorCertificate.checkUnder from Owner36LookupBlocks

local instance : LookupSource :=
  ⟨Owner36Adaptive25G00.Owner36FullChecks.packedOracle,
   Owner36Adaptive25G00.Owner36FullChecks.allAuthentic⟩

private def originalCode : Nat :=
  0x1dfdbedbffbedbedb7ff7f3a9ffffffffff7dbedf7ffffffffe97efffbedbeff6fb6fffdffffd4ffffffffefbffb6db7ffffffff49fdfffff7fb6fffdf7ffefffffba69fffffffedf7fffff7ffffffffe9527bf77fffffb7dbfdb7fbfeefffff3498a4a69299293fffd7fbedb6db6db6ffffe3d209

private def rootState : List (Nat × Int) :=
  (23, (2 : Int) - 35) :: seedSt 36 25

private def rootRemaining : List Nat := [11, 13, 5, 7, 17, 19, 29, 31]
private def childRemaining : List Nat := [13, 5, 7, 17, 19, 29, 31]
private def rootUpper : Nat := 2 ^ 47 - 1

-- All integers are JSON strings, including the 933-bit original stream.
private def natJson (n : Nat) : Json := Json.str (toString n)
private def intJson (x : Int) : Json := Json.str (toString x)
private def intsJson (xs : List Int) : Json := Json.arr (xs.map intJson).toArray
private def natsJson (xs : List Nat) : Json := Json.arr (xs.map natJson).toArray
private def stateJson (s : List (Nat × Int)) : Json :=
  Json.arr (s.map fun p => Json.arr #[natJson p.1, intJson p.2]).toArray

private def traceChildren (bound : Nat) : List Int → Nat → Except String (List Json × Nat)
  | [], stream => .ok ([], stream)
  | x :: xs, stream => do
    let child := (11, x) :: rootState
    let some tail := checkUnder 36 childRemaining child bound stream
      | throw s!"Original checkUnder returned none for child {x}"
    let (rest, finalTail) ← traceChildren bound xs tail
    let row := Json.mkObj [
      ("offset", intJson x),
      ("state", stateJson child),
      ("stream", natJson stream),
      ("tail", natJson tail)]
    return (row :: rest, finalTail)

private def candidateTrace : Except String Json := do
  if !(valid 36 (seedSt 36 25) ((2 : Int) - 35)) then
    throw "The fixed original top-level offset is invalid"
  let token := choice originalCode
  let start := advance originalCode
  let bound := projected 36 rootState rootRemaining rootUpper token
  if bound == 0 then
    throw "The root closes immediately; use a single checked projection instead of this child cut"
  let xs := (offsets 36).filter (valid 36 rootState)
  let (rows, tail) ← traceChildren bound xs start
  if checkUnder 36 rootRemaining rootState rootUpper originalCode != some tail then
    throw "The candidate child trace disagrees with the unchanged original root checker"
  return Json.mkObj [
    ("schema", Json.str "a325-offset2-root-cut-l8f5-v1"),
    ("session", Json.str "sess-20261211-2248-l8f5"),
    ("result_source_sha256", Json.str "88a3844bcd62315c1dbd80bbcc4ff0193dd283767574cac4d72d1da89cf671e9"),
    ("proof_word_sha256", Json.str "55058c8f850d0ad4f83e41a3620b2806580f1c317ed9966e56f3fce7e9f703a5"),
    ("N", natJson 36),
    ("seed", natJson 25),
    ("offset", natJson 2),
    ("original_stream", natJson originalCode),
    ("root_state", stateJson rootState),
    ("root_remaining", natsJson rootRemaining),
    ("child_remaining", natsJson childRemaining),
    ("root_upper", natJson rootUpper),
    ("root_token", natJson token),
    ("children_start", natJson start),
    ("root_bound", natJson bound),
    ("valid_children", intsJson xs),
    ("children", Json.arr rows.toArray),
    ("final_tail", natJson tail),
    ("original_root_consistent", Json.bool true),
    ("kernel_proved", Json.bool false)]

#eval do
  match candidateTrace with
  | .error message => throw (IO.userError message)
  | .ok payload => IO.println ("A325_OFFSET2_TRACE_L8F5 " ++ payload.compress)

end A325480Modular.AnchorCertificate.Offset2TraceL8f5
