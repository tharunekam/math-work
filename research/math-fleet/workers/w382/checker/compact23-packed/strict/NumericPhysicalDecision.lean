import PhysicalDecisionCore

namespace Erdos142Interval90.PhysicalDecision.Numeric
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision.Checked

/-- A leaf stores an index of an interval partition. A split stores its physical
site in six bits and then the two subtrees. The final remaining bit is a sentinel. -/
def decode (widths : Array (List Nat)) (leafBits : Nat) :
    Nat → Nat → Option (Certificate × Nat)
  | 0, _ => none
  | fuel + 1, code =>
    if code = 0 then none
    else if code % 2 = 0 then
      let index := code / 2 % 2^leafBits
      some (.leaf (widths[index]?.getD []), code / 2^(leafBits + 1))
    else
      match decode widths leafBits fuel (code / 128) with
      | none => none
      | some (omitted, tail) =>
        match decode widths leafBits fuel tail with
        | none => none
        | some (selected, remaining) =>
          some (.split (45 + code / 2 % 64) omitted selected, remaining)

def unpack (widths : Array (List Nat)) (leafBits code : Nat) : Certificate :=
  match decode widths leafBits 64 code with
  | some (certificate, 1) => certificate
  | _ => .leaf []

structure Entry where
  left : Nat
  upper : Nat
  program : Nat

def Entry.check (widths : Array (List Nat)) (leafBits : Nat) (entry : Entry) : Bool :=
  (unpack widths leafBits entry.program).check intervalCaps entry.upper entry.left 0

theorem entry_sound {widths : Array (List Nat)} {leafBits : Nat} {entry : Entry}
    (checked : entry.check widths leafBits = true)
    {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = entry.left) :
    count s 45 45 ≤ entry.upper :=
  result free fixed (unpack widths leafBits entry.program) checked

theorem rows_sound {widths : Array (List Nat)} {leafBits : Nat} {rows : List Entry}
    (checked : rows.all (Entry.check widths leafBits) = true)
    {entry : Entry} (member : entry ∈ rows)
    {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = entry.left) :
    count s 45 45 ≤ entry.upper :=
  entry_sound (List.all_eq_true.mp checked entry member) free fixed

#print axioms entry_sound
#print axioms rows_sound
end Erdos142Interval90.PhysicalDecision.Numeric
