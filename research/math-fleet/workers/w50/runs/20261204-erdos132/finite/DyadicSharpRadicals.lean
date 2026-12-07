import Init

namespace Erdos132.DyadicSharpRadicals
open Lean.Grind

universe u
variable {R : Type u} [CommRing R]

/-- The ring-center and marked squared distance identities for any selected abscissa. -/
theorem circle_and_cross (h t y w : R) (ordinate : y^2=2*h*t-t^2-2) (radical : w^2=2) :
    (t-h)^2+y^2=h^2-2 ∧ (t-w)^2+y^2=2*(h-w)*t := by
  rw [ordinate]
  grind

def units : List Nat → Nat
  | [] => 1
  | i::is => (4*i+3)*units is

def radicands : List Nat → Nat
  | [] => 1
  | i::is => (2*(4*i+3))*radicands is

/-- Every subcollection of k radicals has exactly the displayed factor 2^k. -/
theorem factor (indices : List Nat) :
    radicands indices=2^indices.length*units indices := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [radicands,units,List.length_cons,Nat.pow_succ,ih]
    grind

/-- The integral unit factor of a product is 1 or 3 modulo four according
to the parity of its number of chosen radicands. -/
theorem unit_residue (indices : List Nat) :
    units indices%4=if indices.length%2=0 then 1 else 3 := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    change ((4*i+3)*units is)%4=if (is.length+1)%2=0 then 1 else 3
    rw [Nat.mul_mod]
    have odd : (4*i+3)%4=3 := by omega
    rw [odd,ih]
    by_cases par : is.length%2=0
    · have next : (is.length+1)%2≠0 := by omega
      simp [par,next]
    · have next : (is.length+1)%2=0 := by omega
      simp [par,next]

private theorem odd_square (m : Nat) (odd : m%2=1) : m^2%4=1 := by
  rw [Nat.pow_succ,Nat.pow_one,Nat.mul_mod]
  have cases : m%4=1 ∨ m%4=3 := by omega
  rcases cases with h|h <;> rw [h] <;> decide

/-- Once the power of two is removed an odd-cardinality product cannot
be an odd rational square, even with an arbitrary odd denominator. -/
theorem not_odd_squareclass (indices : List Nat) (par : indices.length%2=1)
    (a b : Nat) (oa : a%2=1) (ob : b%2=1) :
    units indices*b^2≠a^2 := by
  intro eq
  have bad := congrArg (fun n : Nat => n%4) eq
  change (units indices*b^2)%4=a^2%4 at bad
  rw [Nat.mul_mod,unit_residue,odd_square a oa,odd_square b ob] at bad
  have nz : indices.length%2≠0 := by omega
  simp [nz] at bad

end Erdos132.DyadicSharpRadicals

#print axioms Erdos132.DyadicSharpRadicals.circle_and_cross
#print axioms Erdos132.DyadicSharpRadicals.factor
#print axioms Erdos132.DyadicSharpRadicals.unit_residue
#print axioms Erdos132.DyadicSharpRadicals.not_odd_squareclass
