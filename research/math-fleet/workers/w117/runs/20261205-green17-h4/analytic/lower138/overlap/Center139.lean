import Qualified139

/-! Exact size of the only unsolved central window of a putative ten-red 139-cell interval. -/

namespace Green17Tight139
open Green17Prefix204

theorem model_center_six (f : Nat → Bool) (m : Model f) :
    count f 37 65=6 ∧ count f 0 139=10 := by
  have e := edge_bands f m 0 (by decide)
  change count f 0 17=1 ∧ count f 17 17=1 ∧ count f 102 17=1 ∧ count f 119 17=1 at e
  have b0 := forced_blue f m 34 (Or.inr (Or.inr (Or.inl rfl))) 0 (by decide)
  have b1 := forced_blue f m 34 (Or.inr (Or.inr (Or.inl rfl))) 1 (by decide)
  have b2 := forced_blue f m 34 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide)
  have z : count f 34 3=0 := by simp [count,b0,b1,b2]
  have long := m.long 0 (by decide)
  have cap := m.cap
  have a : count f 0 34=count f 0 17+count f 17 17 := count_join f 0 17 17
  have b : count f 0 37=count f 0 34+count f 34 3 := count_join f 0 34 3
  have c : count f 0 102=count f 0 37+count f 37 65 := count_join f 0 37 65
  have d : count f 0 119=count f 0 102+count f 102 17 := count_join f 0 102 17
  have h : count f 0 136=count f 0 119+count f 119 17 := count_join f 0 119 17
  have i : count f 0 139=count f 0 136+count f 136 3 := count_join f 0 136 3
  omega

theorem six_in_original_center (f : Nat → Bool) (m : Original f) (cap : count f 0 139≤10) :
    count f 37 65=6 ∧ count f 0 139=10 := model_center_six f (of_original f m cap)

#print axioms six_in_original_center
end Green17Tight139
