import W51SponsorSparseSearch

/-! A sharp finite horizon for GE2 at population budget 16.
The earlier witness and empty level use the ordinary Lean kernel. -/
namespace W51.Sparse16

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
open W51.SponsorSparseSearch (frontier escape_of_empty boolean_iff frontier_spec width)

theorem empty_level : frontier 16 28=[] := by decide +kernel

theorem lower_witness : GE2 (tr 189121918550294) 27 ∧ wtH 54 189121918550294 ≤ 16 := by
  refine ⟨(boolean_iff _ _ (by decide)).mp (by decide +kernel),by decide +kernel⟩

theorem finite_escape (y : Nat) (pop : wtH y y≤16) : ¬GE2 (tr y) 28 :=
  escape_of_empty 16 28 y empty_level pop

theorem prefix_floor (m y : Nat) (late : 28≤m) (valid : GE2 (tr y) m) : 17≤wtH (2*m) y :=
  W51.SponsorSparseSearch.floor_at_or_after 16 28 empty_level m y late valid

theorem first_empty (m : Nat) : frontier 16 m=[] ↔ 28≤m :=
  W51.SponsorSparseSearch.sharp_horizon 16 27 189121918550294 empty_level (by decide +kernel)
    lower_witness.1 lower_witness.2 m

#print axioms first_empty
#print axioms empty_level
#print axioms lower_witness
#print axioms finite_escape
#print axioms prefix_floor
end W51.Sparse16
