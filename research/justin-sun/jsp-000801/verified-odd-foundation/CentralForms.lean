module

public import Mathlib.Data.Int.Basic

@[expose] public section
namespace JSP801

/-- Two possible orientations of a signed-sum label. -/
def UpToSign (x s : ℤ) : Prop := x = s ∨ x = -s

/-- The only full-support sign patterns whose absolute value can be smaller
than the smallest positive basis element, with the small side of the cut
chosen to have cardinality at most two. -/
theorem central_full_forms {a b c d e x u v w y z : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hx : 0 < x) (small : x < a) (value : x = u*a + v*b + w*c + y*d + z*e)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hw : w = 1 ∨ w = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    UpToSign x (-a-b-c-d+e) ∨ UpToSign x (a-b-c-d+e) ∨
    UpToSign x (-a+b-c-d+e) ∨ UpToSign x (-a-b+c-d+e) ∨
    UpToSign x (-a-b-c+d+e) ∨ UpToSign x (-a-b+c+d-e) := by
  unfold UpToSign
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    omega

/-- Small cut values prohibit nested distinct small sides. A nonempty gap
between the sides contributes at least the smallest basis element. -/
theorem central_incomparable {m total s t x y : ℤ} (_hm : 0 < m)
    (hx : 0 < x) (hy : 0 < y) (xs : x < m) (ys : y < m)
    (sx : UpToSign x (2*s-total)) (sy : UpToSign y (2*t-total)) :
    t < s + m := by
  rcases sx with h | h <;> rcases sy with k | k <;> omega

/-- Small cut values prohibit disjoint small sides when the complement
contains an entry of size at least the smallest basis element. -/
theorem central_intersect {m total s t x y : ℤ} (_hm : 0 < m)
    (hx : 0 < x) (hy : 0 < y) (xs : x < m) (ys : y < m)
    (sx : UpToSign x (2*s-total)) (sy : UpToSign y (2*t-total)) :
    total < s+t+m := by
  rcases sx with h | h <;> rcases sy with k | k <;> omega

#print axioms central_full_forms
#print axioms central_incomparable
#print axioms central_intersect
end JSP801
