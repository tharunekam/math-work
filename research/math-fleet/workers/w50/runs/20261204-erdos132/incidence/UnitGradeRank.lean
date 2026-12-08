import Mathlib

namespace Erdos132.UnitGradeRank

theorem line_trace {F : Type*} [CommRing F] (h3 : (3:F)=0) (x y : F) :
    x*y+(x-1)*(y-1)+(x+1)*(y+1) = -1 := by
  linear_combination (x*y+1)*h3

/-- Orthogonal to the unit diagonal and zero split norm forces zero. -/
theorem zero_of_split_and_sum {F : Type*} [Field F] (x y : F)
    (hprod : x*y=0) (hsum : x+y=0) : x=0 ∧ y=0 := by
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨h, by linear_combination hsum-h⟩
  · exact ⟨by linear_combination hsum-h, h⟩

/-- If the split norm to each of the three points on the prime-field unit line
is zero or one, the point belongs to that line's three-point support. -/
theorem unit_line_capture {F : Type*} [Field F] (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=0 ∨ x*y=1)
    (h1 : (x-1)*(y-1)=0 ∨ (x-1)*(y-1)=1)
    (h2 : (x+1)*(y+1)=0 ∨ (x+1)*(y+1)=1) :
    (x=0 ∧ y=0) ∨ (x=1 ∧ y=1) ∨ (x= -1 ∧ y= -1) := by
  have ht := line_trace h3 x y
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rw [h0,h1,h2] at ht
  · have hh : (1:F)=0 := by linear_combination ht
    exact False.elim (one_ne_zero hh)
  · have hh : (1:F)=0 := by linear_combination h3-ht
    exact False.elim (one_ne_zero hh)
  · have hh : (1:F)=0 := by linear_combination h3-ht
    exact False.elim (one_ne_zero hh)
  · have hs : x+y=0 := by linear_combination h0-h1
    exact Or.inl (zero_of_split_and_sum x y h0 hs)
  · have hh : (1:F)=0 := by linear_combination h3-ht
    exact False.elim (one_ne_zero hh)
  · have hs : (x-1)+(y-1)=0 := by linear_combination h0-h1
    have hz := zero_of_split_and_sum (x-1) (y-1) h1 hs
    exact Or.inr (Or.inl ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩)
  · have hs : (x+1)+(y+1)=0 := by linear_combination h2-h0
    have hz := zero_of_split_and_sum (x+1) (y+1) h2 hs
    exact Or.inr (Or.inr ⟨by linear_combination hz.1, by linear_combination hz.2⟩)
  · have hh : (1:F)=0 := by linear_combination ht-h3
    exact False.elim (one_ne_zero hh)

/-- A third point at unit norm from both 0 and (1,1) is (-1,-1). -/
theorem third_unit_point {F : Type*} [Field F] (h3 : (3:F)=0) (x y : F)
    (h0 : x*y=1) (h1 : (x-1)*(y-1)=1) : x= -1 ∧ y= -1 := by
  have hs : x+y=1 := by linear_combination h0-h1
  have hp : (x+1)*(x+1)=0 := by linear_combination x*hs-h0+x*h3
  have hx : x+1=0 := (mul_eq_zero.mp hp).elim id id
  exact ⟨by linear_combination hx, by linear_combination hs-hx+h3⟩

theorem split_line_collinear {F : Type*} [CommRing F] (x y u v : F)
    (hx : x=y) (hu : u=v) : x*v-y*u=0 := by rw [hx,hu]; ring

theorem rank_two_singleton_and_five (n a b : ℕ)
    (h : n ≤ a*b) (ha : a ≤ 2) (hb : b ≤ 5) : n ≤ 10 := by nlinarith

end Erdos132.UnitGradeRank

#print axioms Erdos132.UnitGradeRank.line_trace
#print axioms Erdos132.UnitGradeRank.zero_of_split_and_sum
#print axioms Erdos132.UnitGradeRank.unit_line_capture
#print axioms Erdos132.UnitGradeRank.third_unit_point
#print axioms Erdos132.UnitGradeRank.split_line_collinear
#print axioms Erdos132.UnitGradeRank.rank_two_singleton_and_five
