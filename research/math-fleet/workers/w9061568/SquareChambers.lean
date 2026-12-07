prelude
import Init.Omega

namespace FourPointLines.SquareChambers

/-- Each regular triangular face consumes one double corner and three sides. -/
theorem irregular_side_identity
    {t₂ t₃ t₄ defect regular sides doubleCorners : Nat}
    (melchior : t₂ = t₄ + 3 + defect)
    (allSides : sides + 3*regular = 4*t₂ + 6*t₃ + 8*t₄)
    (allDoubleCorners : doubleCorners + regular = 4*t₂) :
    sides + 8*defect + 24 = 3*doubleCorners + 6*t₃ := by omega

/-- Single-sector spoiled centers contribute one polygon double corner and
cannot start a double-double polygon side. All triangular double-double
sides face another occurrence of that side on a polygon. -/
theorem counted_corners
    {defect t₃ polygonCorners polygonDD one two three doubleCorners single : Nat}
    (polygons : polygonCorners ≤ 4*defect)
    (singleCorner : polygonDD + single ≤ polygonCorners)
    (oneDouble : one ≤ 6*t₃)
    (doubleSides : two + 3*three ≤ polygonDD)
    (decompose : doubleCorners = polygonCorners + one + 2*two + 3*three) :
    doubleCorners + 2*single ≤ 12*defect + 6*t₃ := by omega

/-- The regular squares carry eight frames. Fifteen transitions in the
comb tree yield at most thirty failing frames per exposed square side. -/
theorem square_face_bound
    {defect t₃ sides doubleCorners single partialTriangles boundary squares faces : Nat}
    (identity : sides + 8*defect + 24 = 3*doubleCorners + 6*t₃)
    (corners : doubleCorners + 2*single ≤ 12*defect + 6*t₃)
    (partialBound : partialTriangles ≤ doubleCorners + 2*single)
    (seams : boundary + 2*doubleCorners + 2*single ≤ sides + 8*defect + partialTriangles)
    (packing : 8*squares ≤ 30*boundary)
    (facePartition : 3*faces + defect = 12*squares + 3*partialTriangles + sides) :
    faces + 368 + 62*single ≤ 381*defect + 284*t₃ := by omega

/-- q counts ordered pairs n(n-1). The coefficient 95/1332 equals
1/14 - 1/9324. The inequality retains the additive constant. -/
theorem explicit_square_coefficient
    {q t₂ t₃ t₄ defect faces single : Nat}
    (pairs : q = 2*t₂ + 6*t₃ + 12*t₄)
    (melchior : t₂ = t₄ + 3 + defect)
    (euler : faces = 1 + t₂ + 2*t₃ + 3*t₄)
    (faceBound : faces + 368 + 62*single ≤ 381*defect + 284*t₃) :
    1332*t₄ + 756 ≤ 95*q := by omega

#print axioms irregular_side_identity
#print axioms counted_corners
#print axioms square_face_bound
#print axioms explicit_square_coefficient
end FourPointLines.SquareChambers
