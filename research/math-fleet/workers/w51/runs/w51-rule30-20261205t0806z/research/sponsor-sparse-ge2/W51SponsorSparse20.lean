import W51Sparse20Layer34

/-! A sharp finite horizon for GE2 at population budget 20.
The earlier witness and empty level use the ordinary Lean kernel. -/
namespace W51.Sparse20

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
open W51.SponsorSparseSearch (frontier escape_of_empty boolean_iff frontier_spec width)

theorem empty_level : frontier 20 34=[] := by
  rw [←W51.SponsorSparseFast.frontier_eq]
  exact W51.SparseBlocks20.level34

theorem lower_witness : GE2 (tr 27994564405653553430) 33 ∧ wtH 66 27994564405653553430 ≤ 20 := by
  refine ⟨(boolean_iff _ _ (by decide)).mp (by decide +kernel),by decide +kernel⟩

theorem finite_escape (y : Nat) (pop : wtH y y≤20) : ¬GE2 (tr y) 34 :=
  escape_of_empty 20 34 y empty_level pop

theorem prefix_floor (m y : Nat) (late : 34≤m) (valid : GE2 (tr y) m) : 21≤wtH (2*m) y :=
  W51.SponsorSparseSearch.floor_at_or_after 20 34 empty_level m y late valid

theorem first_empty (m : Nat) : frontier 20 m=[] ↔ 34≤m :=
  W51.SponsorSparseSearch.sharp_horizon 20 33 27994564405653553430 empty_level (by decide +kernel)
    lower_witness.1 lower_witness.2 m

#print axioms first_empty
#print axioms empty_level
#print axioms lower_witness
#print axioms finite_escape
#print axioms prefix_floor
end W51.Sparse20
