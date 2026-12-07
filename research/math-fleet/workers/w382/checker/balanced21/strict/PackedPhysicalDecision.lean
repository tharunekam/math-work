import PhysicalDecisionCore

namespace Erdos142Interval90.PhysicalDecision.Packed
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision.Checked

/-- Decode a finite tree. A zero introduces a length-prefixed list of interval
widths. Every other character gives the physical site for a two-way split. -/
def decode : Nat → List Char → Option (Certificate × List Char)
  | 0, _ => none
  | fuel + 1, chars =>
    match chars with
    | [] => none
    | tag :: rest =>
      if tag == '0' then
        match rest with
        | [] => none
        | length :: tail =>
          let size := length.toNat - 48
          some (.leaf ((tail.take size).map fun c => c.toNat - 48), tail.drop size)
      else
        match decode fuel rest with
        | none => none
        | some (omitted, tail) =>
          match decode fuel tail with
          | none => none
          | some (selected, remaining) =>
            some (.split (tag.toNat - 4) omitted selected, remaining)

/-- Malformed encodings produce the empty interval partition, whose certificate
check requires the impossible equality between its total width and 45. -/
def unpack (program : String) : Certificate :=
  match decode 64 program.toList with
  | some (certificate, []) => certificate
  | _ => .leaf []

structure Entry where
  left : Nat
  upper : Nat
  program : String

def Entry.check (entry : Entry) : Bool :=
  (unpack entry.program).check intervalCaps entry.upper entry.left 0

theorem entry_sound {entry : Entry} (checked : entry.check = true)
    {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = entry.left) :
    count s 45 45 ≤ entry.upper :=
  result free fixed (unpack entry.program) checked

theorem rows_sound {rows : List Entry} (checked : rows.all Entry.check = true)
    {entry : Entry} (member : entry ∈ rows)
    {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = entry.left) :
    count s 45 45 ≤ entry.upper :=
  entry_sound (List.all_eq_true.mp checked entry member) free fixed

#print axioms entry_sound
#print axioms rows_sound
end Erdos142Interval90.PhysicalDecision.Packed
