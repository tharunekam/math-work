import Mathlib

namespace Erdos552
open scoped BigOperators

-- A high-neighborhood block is entrywise zero if each restricted row
-- sums to zero and all its entries are nonnegative.
theorem odd_inertia_zero_block {ι : Type*} (T : Finset ι)
    (E : ι → ι → ℝ)
    (hn : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ E i j)
    (hs : ∀ i ∈ T, (∑ j ∈ T, E i j) = 0)
    (i j : ι) (hi : i ∈ T) (hj : j ∈ T) : E i j = 0 := by
  classical
  have hle : E i j ≤ ∑ k ∈ T, E i k :=
    Finset.single_le_sum (fun k hk => hn i hi k hk) hj
  rw [hs i hi] at hle
  exact le_antisymm hle (hn i hi j hj)

-- Exact determinant polynomial of the hollow principal block with
-- zero top left 2 by 2 block and cross block [[a,b],[c,d]].
theorem odd_inertia_minor_polynomial (a b c d : ℝ) :
    a*a*d*d - a*b*c*d - b*a*d*c + b*b*c*c = (a*d-b*c)^2 := by ring

theorem odd_inertia_independent_minor (a b c d : ℝ)
    (h : a*d ≠ b*c) :
    0 < a*a*d*d - a*b*c*d - b*a*d*c + b*b*c*c := by
  rw [odd_inertia_minor_polynomial a b c d]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr h)

-- Vanishing all 2 by 2 row minors forces proportionality to a nonzero row.
theorem odd_inertia_proportional {ι : Type*} (u v : ι → ℝ) (k : ι)
    (hu : u k ≠ 0) (h : ∀ j, u k * v j = u j * v k) :
    ∀ j, v j = (v k / u k) * u j := by
  intro j
  calc
    v j = (u k * v j) / u k := by field_simp [hu] <;> ring
    _ = (u j * v k) / u k := by rw [h j]
    _ = (v k / u k) * u j := by ring

-- If two positive class groups have a common label of capacity 2a-1,
-- each group cannot contain a distinct a vertices.
theorem odd_inertia_label_capacity (a x y : ℕ)
    (hx : a ≤ x) (hy : a ≤ y) (hc : x+y < 2*a) : False := by omega

-- Three groups of disjoint label supports each need at least three labels.
theorem odd_inertia_negative_triangle (x y z : ℕ)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (h : x+y+z ≤ 8) : False := by omega

end Erdos552

#print axioms Erdos552.odd_inertia_zero_block
#print axioms Erdos552.odd_inertia_minor_polynomial
#print axioms Erdos552.odd_inertia_independent_minor
#print axioms Erdos552.odd_inertia_proportional
#print axioms Erdos552.odd_inertia_label_capacity
#print axioms Erdos552.odd_inertia_negative_triangle
