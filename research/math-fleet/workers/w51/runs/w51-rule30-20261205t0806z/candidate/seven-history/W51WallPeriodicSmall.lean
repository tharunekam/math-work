import W51WallPeriodicCatalogue

/-! Exact small values of the catalogue proved with kernel reduction.
Each list has one entry per full-line configuration fixed by the
specified number of ticks, by exact_profiles, no_duplicates and unique. -/
namespace W51.PeriodicSmall

open W51.PeriodicCatalogue

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_two : catalogue 1=[[0],[1],[2]] ∧ catalogue 2=[[0,0],[1,1],[2,2]] := by
  decide +kernel

theorem three_four : (catalogue 3).length=15 ∧ (catalogue 4).length=31 := by
  decide +kernel

theorem five : (catalogue 5).length=48 := by
  decide +kernel

#print axioms first_two
#print axioms three_four
#print axioms five
end W51.PeriodicSmall
