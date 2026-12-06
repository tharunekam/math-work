import W51SponsorSparseSearch

/-! A sharp finite horizon for GE2 at population budget 12.
The earlier witness and empty level use the ordinary Lean kernel. -/
namespace W51.Sparse12

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
open W51.SponsorSparseSearch (frontier escape_of_empty boolean_iff frontier_spec width)

theorem empty_level : frontier 12 22=[] := by decide +kernel

theorem lower_witness : GE2 (tr 5918572822) 21 ∧ wtH 42 5918572822 ≤ 12 := by
  refine ⟨(boolean_iff _ _ (by decide)).mp (by decide +kernel),by decide +kernel⟩

theorem finite_escape (y : Nat) (pop : wtH y y≤12) : ¬GE2 (tr y) 22 :=
  escape_of_empty 12 22 y empty_level pop

theorem prefix_floor (m y : Nat) (late : 22≤m) (valid : GE2 (tr y) m) : 13≤wtH (2*m) y :=
  W51.SponsorSparseSearch.floor_at_or_after 12 22 empty_level m y late valid

theorem first_empty (m : Nat) : frontier 12 m=[] ↔ 22≤m :=
  W51.SponsorSparseSearch.sharp_horizon 12 21 5918572822 empty_level (by decide +kernel)
    lower_witness.1 lower_witness.2 m

#print axioms first_empty
#print axioms empty_level
#print axioms lower_witness
#print axioms finite_escape
#print axioms prefix_floor
end W51.Sparse12
