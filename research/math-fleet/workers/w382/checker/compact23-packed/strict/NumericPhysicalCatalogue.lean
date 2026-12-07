import NumericPhysicalDecision
import PhysicalCatalogueBridge

namespace Erdos142Interval90.PhysicalDecision.Numeric
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision.Checked

def bounds (rows : List Entry) : List (Nat × Nat) :=
  rows.map fun entry => (entry.left, entry.upper)

theorem checked_rows {widths : Array (List Nat)} {leafBits : Nat} {rows : List Entry}
    (checked : rows.all (Entry.check widths leafBits) = true) :
    Accurate (bounds rows) := by
  intro pair member
  obtain ⟨entry, inRows, rfl⟩ := List.mem_map.mp member
  intro s free fixed
  exact rows_sound checked inRows free fixed

/-- Transfer complete seed coverage to the packed physical certificates through
the existing containment theorem. Extra selected sites in the left half are allowed. -/
theorem through_catalogue {widths : Array (List Nat)} {leafBits : Nat}
    {words : List Nat} {rows : List Entry}
    (cover : CatalogueCovered words) (same : words = rows.map Entry.left)
    (headers : rows.all (fun entry => decide (entry.upper = 17 ∧ entry.left < 2^45)) = true)
    (checked : rows.all (Entry.check widths leafBits) = true)
    {s : Nat → Bool} (free : Free s 90) (dense : 23 ≤ count s 0 45) :
    count s 45 45 ≤ 17 := by
  apply dense_right cover (checked_rows checked) ?_ free dense
  intro word member
  rw [same] at member
  obtain ⟨entry, inRows, rfl⟩ := List.mem_map.mp member
  have header := of_decide_eq_true (List.all_eq_true.mp headers entry inRows)
  refine ⟨?_, header.2⟩
  exact List.mem_map.mpr ⟨entry, inRows, by rw [header.1]⟩

#print axioms checked_rows
#print axioms through_catalogue
end Erdos142Interval90.PhysicalDecision.Numeric
