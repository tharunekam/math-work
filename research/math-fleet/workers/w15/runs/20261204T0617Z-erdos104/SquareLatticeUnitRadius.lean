prelude
import Init.Omega

namespace SquareLatticeUnitRadius

private theorem three_not_square (t : Nat) (h : t*t = 3) : False := by
  by_cases small : t < 2
  · have one : t = 0 ∨ t = 1 := by omega
    rcases one with e | e <;> subst t <;> contradiction
  · have two : 2 ≤ t := by omega
    have four : 2*2 ≤ t*t := Nat.mul_le_mul two two
    omega

/-- At unit radius, a positive integral squared chord and integral area leave two cases. -/
theorem squared_chord_cases (m t : Nat) (pos : 0 < m) (bound : m ≤ 4)
    (area : t*t = m*(4-m)) : m = 2 ∨ m = 4 := by
  have casesm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases casesm with e | e | e | e
  · subst m; exact False.elim (three_not_square t area)
  · exact Or.inl e
  · subst m; exact False.elim (three_not_square t area)
  · exact Or.inr e

/-- Indicator of the four deleted residues in one 4-by-4 periodic tile. -/
def deleted (x y : Nat) : Nat :=
  if y%4 == 0 && x%4 < 2 || y%4 == 2 && 2 ≤ x%4 then 1 else 0

/-- Every lattice center has one deleted and three retained nearest neighbors, modulo 4. -/
theorem one_missing_neighbor (x y : Nat) :
    deleted (x+1) y + deleted (x+3) y +
    deleted x (y+1) + deleted x (y+3) = 1 := by
  have hx : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  have hy : y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 := by omega
  have hx1 : (x+1)%4 = (x%4+1)%4 := by omega
  have hx3 : (x+3)%4 = (x%4+3)%4 := by omega
  have hy1 : (y+1)%4 = (y%4+1)%4 := by omega
  have hy3 : (y+3)%4 = (y%4+3)%4 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [deleted, hx1, hx3, hy1, hy3, hx, hy]

end SquareLatticeUnitRadius

#print axioms SquareLatticeUnitRadius.squared_chord_cases
#print axioms SquareLatticeUnitRadius.one_missing_neighbor
