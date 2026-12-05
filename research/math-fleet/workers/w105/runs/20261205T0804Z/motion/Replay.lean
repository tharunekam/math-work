import LargeMotion

namespace SunLargeMotion

/-- The displayed integer itself has a representation using both smooth roots equal to one. -/
theorem represented_large_case :
    1+1+3000016000021*3000016000021+4000013000010*4000013000010 =
      (25000200000631000932000543 : Nat) := by decide

/-- Consecutive squares locate the two greedy free roots after reserving two units. -/
theorem centers_large_case :
    let n : Nat := 25000200000631000932000543
    let x : Nat := 5000020000023
    let y : Nat := 1000005
    x*x ≤ n-2 ∧ n-2 < (x+1)*(x+1) ∧
    y*y ≤ n-2-x*x ∧ n-2-x*x < (y+1)*(y+1) := by decide

#print axioms no_representation_in_box
#print axioms represented_large_case
#print axioms centers_large_case

end SunLargeMotion
