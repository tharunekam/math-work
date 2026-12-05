import Mathlib.Tactic

namespace Erdos64C8

/-- Small triangle-covered graphs have at most ten triangles as soon as the
triangle intersection graph is known to be a pseudoforest. -/
theorem triangle_count_le_ten {n s t e : ℕ} (order : n ≤ 20) (positive : 5 ≤ s)
    (incidences : 3 * t + s = 2 * n) (intersections : e + s = n)
    (sparse : t ≤ 11 → e ≤ t) : t ≤ 10 := by
  have ht : t ≤ 11 := by omega
  have he := sparse ht
  omega

/-- In a nontrivial forest choose a leaf in a largest tree with m vertices.
It needs four destinations, and it can use at most one in each other component
plus the vertices at distance at least seven in its own tree. These bounds
force a small singleton component that cannot supply its six destinations. -/
theorem triangle_forest_excluded {n t c m : ℕ}
    (order : n ≤ 20) (forest : n = 2 * t + c) (components : 1 ≤ c)
    (sizes : c ≤ t) (largest : m + c ≤ t + 1)
    (leaf : 4 ≤ c - 1 + (m - 7))
    (singleton : t < 2 * c → m ≤ 5 → 6 ≤ c - 1) : False := by
  have ht : t ≤ 10 := by omega
  have hc : 5 ≤ c := by omega
  have small : t ≤ 7 := by omega
  have crowded : t < 2 * c := by omega
  have hm : m ≤ 5 := by omega
  have required := singleton crowded hm
  omega

/-- If the intersection graph is entirely isolated, all six destinations of
each triangle would have to be among its at most five other triangles. -/
theorem isolated_triangle_forest_excluded {n t : ℕ} (order : n ≤ 20)
    (size : n = 3 * t) (required : 6 ≤ t - 1) : False := by omega

end Erdos64C8
