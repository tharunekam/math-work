prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace TranslationGrid

/-- Orbit arithmetic once free grids supply at most two productive rectangles. -/
theorem free_orbit_bound (free stabilized shorts single triple : Nat)
    (orbit_count : stabilized + 3 * free = 838)
    (short_count : shorts = 738 + 9 * free)
    (line_count : shorts + single + 3 * triple = 117 * free)
    (intersection_pairs : 5562 ≤ triple) :
    162 ≤ free ∧ stabilized ≤ 352 := by omega

/-- A uniform one-rectangle bound would already contradict the plane count. -/
theorem single_rectangle_obstruction (free stabilized shorts single triple : Nat)
    (orbit_count : stabilized + 3 * free = 838)
    (short_count : shorts = 738 + 9 * free)
    (line_count : shorts + single + 3 * triple = 117 * free)
    (one_rectangle : 2 * 5562 ≤ triple) : False := by omega

/-- Consequently at least 663 paired grids in the translation-orbit
representatives must support two distinct pairs of intersecting short lines. -/
theorem many_double_grids (free stabilized shorts single triple double : Nat)
    (orbit_count : stabilized + 3 * free = 838)
    (short_count : shorts = 738 + 9 * free)
    (line_count : shorts + single + 3 * triple = 117 * free)
    (incidence : 2 * 5562 ≤ triple + 2 * double) :
    663 ≤ double := by omega

end TranslationGrid

#print axioms TranslationGrid.free_orbit_bound
#print axioms TranslationGrid.single_rectangle_obstruction
#print axioms TranslationGrid.many_double_grids
