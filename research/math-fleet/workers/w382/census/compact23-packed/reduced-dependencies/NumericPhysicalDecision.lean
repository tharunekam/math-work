import PhysicalDecision
import ForwardCap23
import TruthSelections
import Extrema

namespace Erdos142Interval90.PhysicalDecision.Small
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped

abbrev intervalCaps : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14]
theorem validCaps : CapsValid intervalCaps := ForwardCap23.all

theorem result {s : Nat → Bool} {w target : Nat} (free : Free s 90) (fixed : mask s 0 45 = w)
    (cert : Certificate) (ok : cert.check intervalCaps target w 0 = true) : count s 45 45 ≤ target := by
  apply cert.sound free validCaps target w 0 _ _ ok
  · intro i hit
    by_cases early : i < 45
    · have bit := mask_testBit s 0 45 i early
      rw [fixed, Nat.zero_add] at bit
      exact ⟨by omega,bit.symm.trans hit⟩
    · have small := Erdos142Interval90.TruthColumns.mask_bounded s 0 45
      rw [fixed] at small
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
      exact False.elim (Bool.noConfusion (hit.symm.trans off))
  · intro i h
    simp only [Nat.zero_testBit] at h
    exact False.elim (Bool.noConfusion h)

#print axioms validCaps
#print axioms result
end Erdos142Interval90.PhysicalDecision.Small

namespace Erdos142Interval90.PhysicalDecision.Numeric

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


#print axioms decode
#print axioms unpack
end Erdos142Interval90.PhysicalDecision.Numeric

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
