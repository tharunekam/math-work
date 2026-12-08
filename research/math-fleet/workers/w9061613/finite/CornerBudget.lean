import Std
namespace PentominoCornerBudget

/-- Four lower bounds consume eight of nine holes. The remaining hole either
lies in one quadrant or away from the quadrants in at most one edge strip.
In both cases, two clean neighboring strips share an ordinary double corner
and have ordinary double far endpoints. This applies equally to odd sides,
where the omitted central row and column form the outside region. -/
theorem nine_forces_clean_corner
    (nw ne sw se north east south west middle : Nat)
    (hNW : 2≤nw) (hNE : 2≤ne) (hSW : 2≤sw) (hSE : 2≤se)
    (budget : nw+ne+sw+se+north+east+south+west+middle≤9) :
    (nw=2 ∧ ne=2 ∧ sw=2 ∧ north=0 ∧ west=0) ∨
    (ne=2 ∧ nw=2 ∧ se=2 ∧ north=0 ∧ east=0) ∨
    (sw=2 ∧ nw=2 ∧ se=2 ∧ south=0 ∧ west=0) ∨
    (se=2 ∧ ne=2 ∧ sw=2 ∧ south=0 ∧ east=0) := by
  omega

/-- For four double quadrants and two outside holes, the absence of a clean
neighboring pair forces precisely two opposite contaminated strips. -/
theorem ten_double_opposite
    (north east south west middle : Nat)
    (budget : north+east+south+west+middle≤2)
    (nw : north≠0 ∨ west≠0) (ne : north≠0 ∨ east≠0)
    (sw : south≠0 ∨ west≠0) (se : south≠0 ∨ east≠0) :
    middle=0 ∧ ((north=1 ∧ south=1 ∧ east=0 ∧ west=0) ∨
      (east=1 ∧ west=1 ∧ north=0 ∧ south=0)) := by
  omega

end PentominoCornerBudget
#print axioms PentominoCornerBudget.nine_forces_clean_corner
#print axioms PentominoCornerBudget.ten_double_opposite
