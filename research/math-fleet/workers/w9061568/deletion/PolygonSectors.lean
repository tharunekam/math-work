prelude
import Init.Omega
import Init.Data.List.Basic

/-! Finite counting for regular square chambers in a five-free real line
arrangement. Geometric hypotheses of the face bound are stated explicitly.
The polynomial inequalities, cyclic four-sector bound, local polygon bounds,
sums of local bounds and the final coefficient are checked here. -/
namespace FourPointLines.PolygonSectors

private def bit (b : Bool) : Nat := if b then 1 else 0

private def count (a b c d : Bool) : Nat := bit a + bit b + bit c + bit d

private def surrounded (a b c d : Bool) : Nat :=
  bit (d && a && b) + bit (a && b && c) + bit (b && c && d) + bit (c && d && a)

/-- At a spoiled double vertex, every counted polygon corner and both
its neighboring sectors are irregular. Four sectors are taken in cyclic order. -/
theorem spoiled_vertex (a b c d : Bool) :
    0 < count a b c d →
      (4 - count a b c d) + surrounded a b c d ≤
        count a b c d + 2 * (if count a b c d = 1 then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Counts associated with one face of length at least four. An edge is
of type DD when both endpoints are double vertices. A wedge is a corner
between two DD sides of the polygon. -/
structure Polygon where
  sides : Nat
  doubles : Nat
  dd : Nat
  triangleSides : Nat
  singles : Nat
  wedges : Nat
  polygon : 4 ≤ sides
  cornerCount : doubles ≤ sides
  /-- A single-irregular-sector corner cannot start a DD edge. -/
  singleEdge : dd + singles ≤ doubles
  /-- Each counted triangular neighbor lies across a DD edge. -/
  triangleEdge : triangleSides ≤ dd
  /-- Count endpoints of DD sides at double corners. -/
  ddEndpoints : 2 * dd ≤ doubles + wedges
  /-- Count all edge ends incident with double corners. -/
  doubleEnds : 2 * doubles ≤ sides + dd
  /-- In a mixed cyclic word at least one double corner precedes a non-double. -/
  brokenRun : 0 < doubles → doubles < sides → dd < doubles
  /-- Both neighbors of a single-irregular-sector corner are non-double. -/
  singleNeighbors : 0 < singles → doubles + 2 ≤ sides
  /-- Opposite DD sides of an all-double quadrilateral cannot both have
  triangular neighbors in the dual line arrangement. -/
  oppositeSides : sides = 4 → doubles = 4 → triangleSides ≤ 2

/-- Local weighted bound, including the quadrilateral and pentagon cases. -/
theorem local_polygon (p : Polygon) :
    32*p.doubles + 79*p.triangleSides + 15*p.dd + 32*p.singles ≤
      282*(p.sides-3) + 16*p.wedges := by
  obtain ⟨s,c,e,t,a,w,hs,hc,hea,hte,hew,hce,hbroken,hsingle,hop⟩ := p
  dsimp
  by_cases h4 : s = 4
  · by_cases hall : c = 4
    · have ht := hop h4 hall
      omega
    · by_cases hthree : c = 3
      · have hlt := hbroken (by omega) (by omega)
        have ha : a = 0 := by
          by_cases hpos : 0 < a
          · have := hsingle hpos
            omega
          · omega
        omega
      · omega
  · by_cases h5 : s = 5
    · by_cases hall : c = 5
      · omega
      · omega
    · omega

def total (f : Polygon → Nat) : List Polygon → Nat
  | [] => 0
  | p :: ps => f p + total f ps

/-- The local polygon inequality summed over the list of exceptional faces. -/
theorem polygon_sum (ps : List Polygon) :
    32*total Polygon.doubles ps + 79*total Polygon.triangleSides ps +
      15*total Polygon.dd ps + 32*total Polygon.singles ps ≤
      282*total (fun p => p.sides-3) ps + 16*total Polygon.wedges ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [total]
    have := local_polygon p
    omega

/-- Combine the local polygon estimates with the geometric chamber counts.
B is the irregular chamber boundary length, C its double corners, and r the
regular triangles whose double center has an irregular sector. -/
theorem face_bound (ps : List Polygon) (F G U D B C r t₃ : Nat)
    (defect : total (fun p => p.sides-3) ps = D)
    (framePacking : 8*G ≤ 30*U)
    (seams : U + 2*C ≤ B + total Polygon.dd ps + total Polygon.triangleSides ps + r)
    (spoiled : r + total Polygon.wedges ps ≤ C + 2*total Polygon.singles ps)
    (doubleCorners : C ≤ total Polygon.doubles ps + 2*total Polygon.triangleSides ps + 6*t₃)
    (boundary : B + 8*D + 24 = 3*C + 6*t₃)
    (faces : 3*F + D = 12*G + 3*r + B) :
    F + 368 ≤ 159*D + 284*t₃ := by
  have localSum := polygon_sum ps
  rw [defect] at localSum
  omega

/-- A five-free n-point configuration with this chamber bound has at most
(79/1110)n(n-1) four-point lines, with the explicit additive correction. -/
theorem four_point_coefficient (n F D t₃ t₄ : Nat)
    (bound : F + 368 ≤ 159*D + 284*t₃)
    (euler : F = 4*t₄ + D + 2*t₃ + 4)
    (pairs : n*(n-1) = 14*t₄ + 2*D + 6*t₃ + 6) :
    1110*t₄ + 846 ≤ 79*(n*(n-1)) := by
  omega

/-- Cross-multiplied exact gap: 1/14 - 79/1110 = 1/3885. -/
theorem coefficient_gap : (1110-14*79)*3885 = 14*1110 := by decide

#print axioms spoiled_vertex
#print axioms local_polygon
#print axioms polygon_sum
#print axioms face_bound
#print axioms four_point_coefficient
#print axioms coefficient_gap
end FourPointLines.PolygonSectors
