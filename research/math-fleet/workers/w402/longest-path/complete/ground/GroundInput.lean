import PathMemo

/-! Positional lookup for an explicit maximum-path certificate. Every supplied
path, pivot and embedding is rechecked by the graph interpreter. -/
namespace W402.LongestPath.Ground

structure Input where
  instruction : Nat → Nat
  bank : Nat → Nat
  multiple : Nat → List Nat
  retain : Nat → Bool

def digit (width word index : Nat) : Nat :=
  (word >>> (width * index)) % (2 ^ width)

def endpointFronts (order endpoint : Nat) (word : Nat) : List (List Nat) :=
  if order = 0 then [] else
    let point := digit 5 word
    if point 0 = endpoint then
      [(List.range (order - 1)).map fun j => point (order - 1 - j)]
    else if point (order - 1) = endpoint then
      [(List.range (order - 1)).map point]
    else []

def read (order : Nat) (input : Input) : Read := fun position _ =>
  let token := input.instruction position
  let tag := token % 32
  let argument := token / 32
  if tag = 0 then
    let image := input.bank (argument % 16384)
    some (.reference (position - argument / 16384) (digit 5 image), 0)
  else
    let pivot := tag - 1
    let ids := if argument = 0 then [] else if argument = 16383 then input.multiple position
      else [argument - 1]
    some (.pivot pivot (fun endpoint =>
      if pivot < order ∧ endpoint ≠ pivot then [] else
        ids.flatMap (fun i => endpointFronts order endpoint (input.bank i))), 0)

def run (order : Nat) (input : Input) : Option (W402.MemoProof.State Diagram) :=
  (program order 16 input.retain (read order input)).visit 128 (pathDiagram order) ⟨0, 0, .empty⟩

theorem exists_of_complete (order : Nat) (input : Input) (ok : (run order input).isSome = true) :
    ∃ out, (program order 16 input.retain (read order input)).visit 128 (pathDiagram order)
      ⟨0, 0, .empty⟩ = some out := by
  change ∃ out, run order input = some out
  cases done : run order input with
  | none => simp only [done, Option.isSome_none, Bool.false_eq_true] at ok
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Ground

#print axioms W402.LongestPath.Ground.exists_of_complete
