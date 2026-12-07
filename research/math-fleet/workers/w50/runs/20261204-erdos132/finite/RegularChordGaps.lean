import Init

namespace Erdos132.RegularChordGaps
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Merging two middle differences destroys the adjacent recurrence unless their sum vanishes. -/
theorem interior (h a b c d : R) (left : h*b=a+c) (right : h*c=b+d)
    (merged : h*(b+c)=a+d) : b+c=0 := by grind

/-- When the two first or last differences merge, the adjacent recurrence detects the removed one. -/
theorem boundary (h a b c d : R) (original : h*c=b+d) (merged : h*c=(a+b)+d) : a=0 := by grind

theorem geometric_shift (t a b c : R) (first : t*a=b) (second : t*b=c) : b*b=a*c := by grind

theorem reversed_ends (t a b c d : R) (first : t*a=b) (last : t*c=d) : b*c=a*d := by grind

end Erdos132.RegularChordGaps
#print axioms Erdos132.RegularChordGaps.interior
#print axioms Erdos132.RegularChordGaps.boundary
#print axioms Erdos132.RegularChordGaps.geometric_shift
#print axioms Erdos132.RegularChordGaps.reversed_ends
