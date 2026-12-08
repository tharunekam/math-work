import NineHoles

namespace PentominoNineHoles

inductive Zone | nw | ne | se | sw | north | east | south | west | middle
  deriving DecidableEq

/-- The nine disjoint regions cut off by the outer fifteen rows and columns. -/
def locate (n : Nat) (p : Nat × Nat) : Zone :=
  if p.1 < 15 then
    if p.2 < 15 then .nw else if n ≤ p.2 + 15 then .ne else .north
  else if n ≤ p.1 + 15 then
    if p.2 < 15 then .sw else if n ≤ p.2 + 15 then .se else .south
  else if p.2 < 15 then .west else if n ≤ p.2 + 15 then .east else .middle

def countZone (n : Nat) (holes : List (Nat × Nat)) (z : Zone) :=
  (holes.filter fun p => decide (locate n p = z)).length

theorem perimeter_budget (n : Nat) (holes : List (Nat × Nat)) :
    countZone n holes .nw + countZone n holes .ne + countZone n holes .se +
    countZone n holes .sw + countZone n holes .north + countZone n holes .east +
    countZone n holes .south + countZone n holes .west ≤ holes.length := by
  induction holes with
  | nil => simp [countZone]
  | cons cell rest ih =>
    cases h : locate n cell <;>
      simp [countZone, h] at ih ⊢ <;> omega

/-- Disjoint-region budget for actual point lists, with no restrictions
on the positions of the ninth hole or on the center of the board. -/
theorem some_usable_corner (n : Nat) (holes : List (Nat × Nat)) (budget : holes.length ≤ 9)
    (nw : 2 ≤ countZone n holes .nw) (ne : 2 ≤ countZone n holes .ne)
    (se : 2 ≤ countZone n holes .se) (sw : 2 ≤ countZone n holes .sw) :
    let c := countZone n holes
    (c .nw = 2 ∧ c .ne = 2 ∧ c .sw = 2 ∧ c .west = 0 ∧ c .north = 0) ∨
    (c .ne = 2 ∧ c .se = 2 ∧ c .nw = 2 ∧ c .north = 0 ∧ c .east = 0) ∨
    (c .se = 2 ∧ c .sw = 2 ∧ c .ne = 2 ∧ c .east = 0 ∧ c .south = 0) ∨
    (c .sw = 2 ∧ c .nw = 2 ∧ c .se = 2 ∧ c .south = 0 ∧ c .west = 0) :=
  clean_double_corner _ _ _ _ _ _ _ _ nw ne se sw (Nat.le_trans (perimeter_budget n holes) budget)

end PentominoNineHoles

#print axioms PentominoNineHoles.some_usable_corner
