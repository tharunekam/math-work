import Mathlib.Tactic

namespace Erdos132.ThreePrimeMirror

/-- The mirror congruences for a starred triple cannot coexist outside characteristics 5 and 7.
This calculation is valid in every field and imposes no bound on its residue degree. -/
theorem no_three_mirrors {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) (h7 : (7 : K) ≠ 0)
    (r s : K) (r0 : r ≠ 0) (r1 : r ≠ 1) (sr : s ≠ r)
    (first : r*s = r-1)
    (second : s = r-r^2 ∨ s*(r-1) = r^2)
    (third : r = s-s^2 ∨ r*(s-1) = s^2) : False := by
  have hr : r^2+1=0 ∨ r^3-r^2+2*r-1=0 := by
    rcases second with h | h
    · left
      have p : (r-1)*(r^2+1)=0 := by linear_combination r*h-first
      exact (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr r1)
    · right
      linear_combination (r-1)*first-r*h
  have hs : r^3-r+1=0 ∨ s^2+1=0 := by
    rcases third with h | h
    · left
      linear_combination r^2*h+(1-r*s)*first
    · right
      linear_combination first-h
  rcases hr with h | h <;> rcases hs with g | g
  · have linear : 2*r-1=0 := by linear_combination r*h-g
    apply h5
    linear_combination 4*h-(2*r+1)*linear
  · have product : (s-r)*(s+r)=0 := by linear_combination g-h
    have sum := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr sr)
    have two : r=2 := by linear_combination r*sum-h-first
    apply h5
    linear_combination h-(r+2)*two
  · have product : (r-1)*(r-2)=0 := by linear_combination g-h
    have two := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr r1)
    apply h7
    linear_combination g-(r^2+2*r+3)*two
  · have product : r^2*(s^2-r)=0 := by
      linear_combination (r*s+(r-1))*first-h
    have sq := (mul_eq_zero.mp product).resolve_left (pow_ne_zero 2 r0)
    have negOne : r+1=0 := by linear_combination g-sq
    have two : s=2 := by linear_combination (s-1)*negOne-first
    apply h5
    linear_combination g-(s+2)*two

#print axioms no_three_mirrors
end Erdos132.ThreePrimeMirror
