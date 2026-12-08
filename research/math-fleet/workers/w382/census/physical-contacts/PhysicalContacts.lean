import DensePhysical23Upper
import DenseRightResults

namespace Erdos142Interval90.DenseRightSpectrum.PhysicalContacts

open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DensePopulation.P23
open Erdos142Interval90.DenseRightSpectrum.Checked

set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- The first mask selects positions 0 through 44. Bit 0 of the second mask
selects position 45. Both masks are written in increasing physical order. -/
def boards : List (Nat × Nat) :=
  [(7813696174263, 32584257250320),
   (9582948058039, 31172110205952),
   (12765865814199, 29871874277378),
   (16230266246887, 32588944375812),
   (21490249504487, 32587819646984),
   (21490249504487, 32588893388808),
   (25181405161655, 11844326527680),
   (25181405161655, 16242373034688),
   (25181405161655, 16294449513152),
   (25181405161655, 25090005664448),
   (25181405161655, 25090542535360),
   (25181405161655, 29488589046464),
   (25181405161655, 29501473948352),
   (25181405161655, 31687612302016),
   (26625444631399, 30285717438464),
   (27403407863021, 29426462655488),
   (31489444416413, 28841902956544)]

/-- Stable bucketing by the low `bits` sites. The source pages of the
physical coverage proof are indexed by the low twelve bits. -/
private def lowBuckets : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | k + 1, a :: b :: tail =>
    let xs := a :: b :: tail
    lowBuckets k (xs.filter (fun w => !(w.testBit k))) ++
      lowBuckets k (xs.filter (fun w => w.testBit k))

private theorem mem_lowBuckets (w : Nat) (bits : Nat) (xs : List Nat) :
    w ∈ lowBuckets bits xs ↔ w ∈ xs := by
  induction bits generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons a tail =>
      cases tail with
      | nil => rfl
      | cons b tail =>
        simp only [lowBuckets, List.mem_append, ih, List.mem_filter]
        cases h : w.testBit k <;> simp

private theorem routed_left_keys :
    lowBuckets 12 ((entries.take 2892).map Entry.left) = recoveredWords := by
  decide +kernel

private theorem has_entry {s : Nat → Bool} (free : Free s 90)
    (size : count s 0 45 = 23) :
    ∃ e ∈ entries, e.left = mask s 0 45 := by
  have half : Free s 45 := by
    intro a d positive inside x₀ x₁ x₂ x₃
    exact free a d positive (by omega) x₀ x₁ x₂ x₃
  have member := RangedCatalogue.complete recoveredCover s half size
  rw [← routed_left_keys] at member
  have indexed := (mem_lowBuckets _ _ _).mp member
  obtain ⟨e, present, same⟩ := List.mem_map.mp indexed
  exact ⟨e, List.mem_of_mem_take present, same⟩

private def contacts : List (Nat × Nat) :=
  entries.flatMap (fun e => e.contacts.map (fun w => (e.left, w)))

private theorem all_listed : contacts.all boards.contains = true := by
  decide +kernel

private theorem all_realized : boards.all (fun p =>
    realized p.1 p.2 17 && decide (count (whole p.1 p.2).testBit 0 45 = 23)) = true := by
  decide +kernel

/-- Exactly seventeen oriented boards have 23 selected left positions and
17 selected right positions while avoiding every four-term progression. -/
theorem physical_contacts_iff (left right : Nat) :
    (left, right) ∈ boards ↔ ∃ s : Nat → Bool,
      Free s 90 ∧ count s 0 45 = 23 ∧ count s 45 45 = 17 ∧
      mask s 0 45 = left ∧ mask s 45 45 = right := by
  constructor
  · intro member
    have tested := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp all_realized (left, right) member)
    have valid := Bool.and_eq_true_iff.mp tested.1
    have bits : mask (whole left right).testBit 0 45 = left ∧
        mask (whole left right).testBit 45 45 = right ∧
        count (whole left right).testBit 45 45 = 17 := of_decide_eq_true valid.2
    exact ⟨(whole left right).testBit, PackedFree.sound _ _ valid.1,
      of_decide_eq_true tested.2, bits.2.2, bits.1, bits.2.1⟩
  · rintro ⟨s, free, size, rightSize, leftMask, rightMask⟩
    obtain ⟨e, present, key⟩ := has_entry free size
    have atRight : right ∈ e.contacts :=
      ((exact_entries e present).2.2 right).mpr
        ⟨s, free, key.symm, rightMask, rightSize⟩
    have pair : (left, right) ∈ contacts := by
      apply List.mem_flatMap.mpr
      refine ⟨e, present, List.mem_map.mpr ⟨right, atRight, ?_⟩⟩
      rw [key, leftMask]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all_listed _ pair)

theorem number_of_boards : boards.length = 17 ∧ boards.Nodup := by decide +kernel

theorem number_of_left_masks : (boards.map Prod.fst).eraseDups.length = 9 := by decide +kernel

#print axioms physical_contacts_iff
#print axioms number_of_boards
#print axioms number_of_left_masks

end Erdos142Interval90.DenseRightSpectrum.PhysicalContacts
