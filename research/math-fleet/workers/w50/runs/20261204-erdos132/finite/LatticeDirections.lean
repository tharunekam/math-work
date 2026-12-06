import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Rat

namespace Erdos132.LatticeDirections

open Finset
open scoped Classical

/-- The vertical direction is none; every other integer displacement has a
rational slope. Opposite nonzero displacements give the same direction. -/
def slope (u : ℤ × ℤ) : Option ℚ :=
  if u.1=0 then none else some ((u.2:ℚ)/(u.1:ℚ))

/-- Identify the two slopes interchanged by reflection in a coordinate axis. -/
def fold (s : Option ℚ) : Option ℚ := s.map abs

noncomputable def dirs {α : Type*} (A : Finset α) (site : α → ℤ × ℤ) : Finset (Option ℚ) :=
  A.offDiag.image (fun e => slope (site e.1-site e.2))

noncomputable def folded {α : Type*} (A : Finset α) (site : α → ℤ × ℤ) : Finset (Option ℚ) :=
  (dirs A site).image fold

end Erdos132.LatticeDirections
