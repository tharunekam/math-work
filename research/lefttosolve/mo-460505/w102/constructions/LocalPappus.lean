prelude
import TranslationPlane27

namespace TranslationPlane27

/-- Two three-point lines, their three Pappus crossings, and the join of the
first two crossings in the displayed coordinate model. The required last
crossing is 15, whereas the actual third point on that line is 4. -/
theorem pappus_join_values :
    [join 0 1, join 11 9, join 0 9, join 1 11, join 0 7,
     join 26 11, join 1 7, join 26 9, join 18 5] =
    [26, 7, 18, 18, 5, 5, 15, 15, 4] := rfl

end TranslationPlane27

#print axioms TranslationPlane27.pappus_join_values
