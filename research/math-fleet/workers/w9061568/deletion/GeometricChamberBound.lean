prelude
import SquarePatch
import WeightedPolygonSectors

/-! From a finite framed projective square/chamber system to the four-point
line count. The arrangement supplies local edge gluing, projective line
realization, polygon and star data, and the Euler and incidence identities. -/
namespace FourPointLines.GeometricChamberBound

open WeightedPolygonSectors

universe u v

/-- All data concern a single arrangement. The frame steps refer to its
good squares. The face and star lists enumerate its nontriangular chambers
and spoiled double vertices. Applying the theorem to a real point set
requires constructing these data in its dual arrangement. One must identify
opposite rays and the eight sectors at a quadruple vertex, realize cyclic
strips with five distinct marks on each supporting line, enumerate the faces
and stars, and establish the seam, double-corner, Euler and pair counts below.
Here B counts all irregular side occurrences and C their double corners. -/
theorem four_point_count {V : Type u} {K : Type v} [Lean.Grind.Field K]
    (n F G U D B C r t₃ t₄ : Nat)
    (step back : CombPacking.Move → Fin (8*G) → Option (Fin (8*G)))
    (inverse : ∀ d f g, step d f = some g → back d g = some f)
    (boundarySide : Fin U → Fin G × Fin 4)
    (exposed : ∀ d f, step d f = none → ∃ u, boundarySide u =
      (CombPacking.squareOf f, CombPacking.physicalSide d (CombPacking.orientationOf f)))
    (star : Fin (8*G) → Bool → Bool → SquareStar.Corner V)
    (edgeGluing : SquareStar.PrimitiveEdgeGluing step star)
    (l : SquarePatch.Lines (Fin (8*G)) K) (g : SquarePatch.Realization step l)
    (belongs : ProjectiveChart.Triple K → Prop)
    (rowBelongs : ∀ f side, belongs (l.row f side))
    (cap : SquarePatch.FourLineCap belongs)
    (ps : List Face) (ss : List Star)
    (defect : total (fun p => p.sides-3) ps = D)
    (seams : U + 2*C ≤ B + total (·.dd) ps + total (·.triangleSides) ps + r)
    (spoiled : total Star.triangles ss = r)
    (irregularCorners : total Star.bad ss = C)
    (singles : total Star.singles ss = total (·.singles) ps)
    (wedges : total Star.wedges ss = total (·.wedges) ps)
    (hitsMatch : total Star.hits ss = total Face.hits ps)
    (doubleCorners : C ≤ total (·.doubles) ps + 2*total (·.triangleSides) ps + 6*t₃)
    (boundary : B + 8*D + 24 = 3*C + 6*t₃)
    (faces : 3*F + D = 12*G + 3*r + B)
    (euler : F = 4*t₄ + D + 2*t₃ + 4)
    (pairs : n*(n-1) = 14*t₄ + 2*D + 6*t₃ + 6) :
    900*t₄ + 756 ≤ 64*(n*(n-1)) := by
  have packing := SquarePatch.geometric_square_packing G U step back inverse
    boundarySide exposed star edgeGluing l g belongs rowBelongs cap
  have chamber := WeightedPolygonSectors.face_bound ps ss F G U D B C r t₃
    defect packing seams spoiled irregularCorners singles wedges hitsMatch
    doubleCorners boundary faces
  exact WeightedPolygonSectors.four_point_coefficient n F D t₃ t₄ chamber euler pairs

end FourPointLines.GeometricChamberBound
