import NumericPhysicalCertificate
import PhysicalDecisionSmallCore

namespace Erdos142Interval90.PhysicalDecision.Numeric
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision.Small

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
