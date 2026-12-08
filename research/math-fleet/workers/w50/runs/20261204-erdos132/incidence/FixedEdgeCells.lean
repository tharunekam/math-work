import Mathlib

namespace W50.FixedEdgeCells

/-- A cell in the split norm chart has at most the two swapped solutions. -/
theorem split_cell {F : Type*} [Field F] (x y u v : F)
    (h0 : x*y=u*v) (h1 : (x-1)*(y-1)=(u-1)*(v-1)) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have hs : x+y=u+v := by linear_combination h0-h1
  have hp : (x-u)*(x-v)=0 := by
    calc
      (x-u)*(x-v) = x*(x-(u+v))+u*v := by ring
      _ = x*(x-(x+y))+x*y := by rw [← hs, ← h0]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hp with hu | hv
  · have hx : x=u := sub_eq_zero.mp hu
    left
    refine ⟨hx,?_⟩
    rw [hx] at hs
    exact add_left_cancel hs
  · have hx : x=v := sub_eq_zero.mp hv
    right
    refine ⟨hx,?_⟩
    rw [hx] at hs
    linear_combination hs

/-- A cell in the diagonal norm chart has at most two solutions, related
by reflection in the line of the fixed unit edge. -/
theorem diagonal_cell {F : Type*} [Field F] (c x y u v : F)
    (h2 : (2:F) ≠ 0) (hc : c ≠ 0)
    (h0 : x^2-c*y^2=u^2-c*v^2)
    (h1 : (x-1)^2-c*y^2=(u-1)^2-c*v^2) :
    (x=u ∧ y=v) ∨ (x=u ∧ y= -v) := by
  have hxu : 2*(x-u)=0 := by linear_combination h0-h1
  have hx : x=u := sub_eq_zero.mp ((mul_eq_zero.mp hxu).resolve_left h2)
  rw [hx] at h0
  have hy0 : c*(y^2-v^2)=0 := by linear_combination -h0
  have hy : y^2-v^2=0 := (mul_eq_zero.mp hy0).resolve_left hc
  have hf : (y-v)*(y+v)=0 := by linear_combination hy
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl ⟨hx,sub_eq_zero.mp h⟩
  · right
    refine ⟨hx,?_⟩
    linear_combination h

end W50.FixedEdgeCells

#print axioms W50.FixedEdgeCells.split_cell
#print axioms W50.FixedEdgeCells.diagonal_cell
