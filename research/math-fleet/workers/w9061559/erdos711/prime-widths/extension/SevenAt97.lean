prelude
import Init.Data.Nat.Dvd
import Init.Data.List.Perm
import Init.Data.List.Nat.Range
import Init.RCases

namespace PrimeWidth.SevenAt97

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def start : Nat := 17273669444822
def rows : List Nat := [67, 71, 73, 79, 83, 89, 97]
def neighbors : List Nat :=
  (List.range 200).filter (fun y => rows.any (fun d => decide (d ∣ start + y)))

theorem exact_neighbors : neighbors = [52, 60, 66, 131, 133, 149] := by rfl

/-- No choice of distinct offsets in these 200 integers can serve the seven rows. -/
theorem obstruction (f : Nat → Nat)
    (hits : ∀ d ∈ rows, f d < 200 ∧ d ∣ start + f d)
    (distinct : (rows.map f).Nodup) : False := by
  have inside : rows.map f ⊆ neighbors := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    have rowHit := hits d hd
    exact List.mem_filter.mpr ⟨List.mem_range.mpr rowHit.1,
      List.any_eq_true.mpr ⟨d, hd, decide_eq_true rowHit.2⟩⟩
  have size := distinct.length_le_of_subset inside
  rw [List.length_map, exact_neighbors] at size
  exact (by decide : ¬7 ≤ 6) size

#print axioms exact_neighbors
#print axioms obstruction

end PrimeWidth.SevenAt97
