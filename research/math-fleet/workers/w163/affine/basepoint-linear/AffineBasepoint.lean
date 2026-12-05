prelude
import Init.Data.Bool
import Init.Data.List

namespace W163.AffineBasepoint

def quad (a b c d : Bool) : Bool := a ^^ (b ^^ (c ^^ d))
def tri (a b c : Bool) : Bool := a ^^ (b ^^ c)

/-- Substitution of direction-affine edge labels into a mixed rectangle.
    hu,hv are direction constants; xu,xv are evaluations at its basepoint;
    uv,vu are the two reciprocal cross evaluations. -/
theorem affine_rectangle (hu hv xu xv uv vu : Bool) :
    quad (hu ^^ xu) (hv ^^ (xv ^^ vu))
      (hu ^^ (xu ^^ uv)) (hv ^^ xv) = (uv ^^ vu) := by
  unfold quad
  decide +revert

/-- The change of a graph triangle under translation. -/
theorem translated_triangle (a b c u v w : Bool) :
    (tri (a ^^ u) (b ^^ v) (c ^^ w) ^^ tri a b c) = tri u v w := by
  unfold tri
  decide +revert

/-- Reciprocity and additivity eliminate the translated triangle defect. -/
theorem bilinear_triangle_cancel (u v w : Bool) (h : w = (u ^^ v)) :
    tri u v w = false := by
  cases u <;> cases v <;> cases w <;> simp_all [tri]

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => f x ^^ xorSum f xs

theorem xorSum_congr {α : Type} (f g : α → Bool) (xs : List α)
    (h : ∀ x, x ∈ xs → f x = g x) :
    xorSum f xs = xorSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = g x := h x (by simp)
    have ht : ∀ y, y ∈ xs → f y = g y := by
      intro y hy
      exact h y (by simp [hy])
    simp only [xorSum, hx, ih ht]

/-- A row in a reciprocal table is forced by its basis expansion in the
    other argument. Here xs lists exactly the nonzero basis coefficients. -/
theorem reciprocal_basis_row {α β : Type} (row : α → β → Bool)
    (col : β → α → Bool) (xs : List α) (u : α) (v : β)
    (h : row u v = col v u)
    (expand : col v u = xorSum (col v) xs)
    (agree : ∀ x, x ∈ xs → col v x = row x v) :
    row u v = xorSum (fun x => row x v) xs := by
  rw [h, expand]
  exact xorSum_congr (col v) (fun x => row x v) xs agree

#print axioms affine_rectangle
#print axioms translated_triangle
#print axioms bilinear_triangle_cancel
#print axioms xorSum_congr
#print axioms reciprocal_basis_row

end W163.AffineBasepoint
