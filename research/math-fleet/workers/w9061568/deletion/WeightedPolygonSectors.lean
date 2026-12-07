prelude
import PolygonSectors

/-! Count the incidences between a polygon corner flanked by two DD sides
and its triangular neighbors. DD means that both endpoints are double.
This supplements the cyclic arrangement and chamber-packing estimates. -/
namespace FourPointLines.WeightedPolygonSectors

open PolygonSectors (Polygon)

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + total f as

/-- The four sectors at a double vertex are consecutively labelled. A wedge
is a polygonal sector whose two bounding edges both lead to double vertices. -/
inductive Sector
  | regular | irregularTriangle | otherPolygon | wedge
  deriving DecidableEq

def irregular : Sector → Nat
  | .regular => 0
  | _ => 1

def isWedge : Sector → Nat
  | .wedge => 1
  | _ => 0

def wedgeNeighbor : Sector → Sector → Nat
  | .wedge, .irregularTriangle | .irregularTriangle, .wedge => 1
  | _, _ => 0

def sumFour (f : Sector → Nat) (a b c d : Sector) :=
  f a + f b + f c + f d

def sectorHits (a b c d : Sector) :=
  wedgeNeighbor a b + wedgeNeighbor b c + wedgeNeighbor c d + wedgeNeighbor d a

def allowed (l x r : Sector) : Bool :=
  decide (x ≠ .wedge ∨ (l ≠ .regular ∧ r ≠ .regular))

structure Star where
  a : Sector
  b : Sector
  c : Sector
  d : Sector
  adjacent : allowed d a b && allowed a b c && allowed b c d && allowed c d a
  spoiled : 0 < sumFour irregular a b c d

def Star.bad (s : Star) := sumFour irregular s.a s.b s.c s.d
def Star.triangles (s : Star) := 4 - s.bad
def Star.singles (s : Star) := if s.bad = 1 then 1 else 0
def Star.wedges (s : Star) := sumFour isWedge s.a s.b s.c s.d
def Star.hits (s : Star) := sectorHits s.a s.b s.c s.d

private instance (p : Sector → Prop) [∀ x, Decidable (p x)] :
    Decidable (∀ x, p x) :=
  if h : p .regular ∧ p .irregularTriangle ∧ p .otherPolygon ∧ p .wedge then
    isTrue (fun
      | .regular => h.1
      | .irregularTriangle => h.2.1
      | .otherPolygon => h.2.2.1
      | .wedge => h.2.2.2)
  else isFalse (fun h' => h ⟨h' _, h' _, h' _, h' _⟩)

private theorem all_stars : ∀ a b c d : Sector,
    (allowed d a b && allowed a b c && allowed b c d && allowed c d a) = true →
    0 < sumFour irregular a b c d →
    2*(4-sumFour irregular a b c d) + 2*sumFour isWedge a b c d + sectorHits a b c d ≤
      2*sumFour irregular a b c d + 4*(if sumFour irregular a b c d = 1 then 1 else 0) := by
  decide

/-- All cyclic patterns of a spoiled double vertex, including four irregular
sectors with an arbitrary admissible mix of wedges and triangles. -/
theorem per_star (s : Star) :
    2*s.triangles + 2*s.wedges + s.hits ≤ 2*s.bad + 4*s.singles :=
  all_stars s.a s.b s.c s.d s.adjacent s.spoiled

theorem sum_stars (ss : List Star) :
    2*total Star.triangles ss + 2*total Star.wedges ss + total Star.hits ss ≤
      2*total Star.bad ss + 4*total Star.singles ss := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    simp only [total]
    have := per_star s
    omega

/-- A polygon boundary edge is either not DD, DD with a polygonal
neighbor, or DD with a triangular neighbor. -/
inductive Edge
  | other | polygonDD | triangleDD
  deriving DecidableEq

def isDDEdge : Edge → Nat | .other => 0 | _ => 1
def triangular : Edge → Nat | .triangleDD => 1 | _ => 0
abbrev Corner := Edge × Edge
def ends (f : Edge → Nat) (c : Corner) := f c.1 + f c.2
def wedge (c : Corner) := isDDEdge c.1 * isDDEdge c.2
def cornerHits (c : Corner) := wedge c * ends triangular c

/-- Removing the wedge endpoints from the set of all DD edge ends leaves
at least as many as removing them from its triangular-neighbor subset. -/
private theorem end_budget (cs : List Corner) :
    total (ends triangular) cs + 2*total wedge cs ≤ total cornerHits cs + total (ends isDDEdge) cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have one : ends triangular c + 2*wedge c ≤ cornerHits c + ends isDDEdge c := by
      obtain ⟨l,r⟩ := c
      cases l <;> cases r <;> decide
    simp only [total]
    omega

/-- A polygon together with the two boundary-edge labels at each corner.
Every boundary edge contributes its two ends. -/
structure Face extends Polygon where
  corners : List Corner
  ddEnds : total (ends isDDEdge) corners = 2*dd
  triEnds : total (ends triangular) corners = 2*triangleSides
  wedgeCount : total wedge corners = wedges

def Face.hits (p : Face) := total cornerHits p.corners

theorem per_polygon (p : Face) :
    32*p.doubles + 79*p.triangleSides + 15*p.dd + 32*p.singles ≤
      252*(p.sides-3) + 16*p.wedges + 8*p.hits := by
  have budget := end_budget p.corners
  rw [p.ddEnds, p.triEnds, p.wedgeCount] at budget
  change 2*p.triangleSides + 2*p.wedges ≤ p.hits + 2*p.dd at budget
  have hs := p.polygon
  have hc := p.cornerCount
  have he := p.singleEdge
  have ht := p.triangleEdge
  have hw := p.ddEndpoints
  have hd := p.doubleEnds
  by_cases h4 : p.sides = 4
  · by_cases hall : p.doubles = 4
    · have := p.oppositeSides h4 hall
      omega
    · by_cases hthree : p.doubles = 3
      · have := p.brokenRun (by omega) (by omega)
        have ha : p.singles = 0 := by
          by_cases hpos : 0 < p.singles
          · have := p.singleNeighbors hpos
            omega
          · omega
        omega
      · omega
  · by_cases h5 : p.sides = 5
    · by_cases hall : p.doubles = 5 <;> omega
    · omega

theorem sum_polygons (ps : List Face) :
    32*total (·.doubles) ps + 79*total (·.triangleSides) ps +
      15*total (·.dd) ps + 32*total (·.singles) ps ≤
    252*total (fun p => p.sides-3) ps + 16*total (·.wedges) ps + 8*total Face.hits ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [total]
    have := per_polygon p
    omega

/-- The stars and polygon boundaries enumerate the same wedges, single
irregular sectors and marked wedge-side incidences. The remaining premises
are the seam, Euler, double-corner and frame counts of the arrangement. -/
theorem face_bound (ps : List Face) (ss : List Star) (F G U D B C r t₃ : Nat)
    (defect : total (fun p => p.sides-3) ps = D)
    (framePacking : 8*G ≤ 30*U)
    (seams : U + 2*C ≤ B + total (·.dd) ps + total (·.triangleSides) ps + r)
    (spoiled : total Star.triangles ss = r)
    (irregularCorners : total Star.bad ss = C)
    (singles : total Star.singles ss = total (·.singles) ps)
    (wedges : total Star.wedges ss = total (·.wedges) ps)
    (hitsMatch : total Star.hits ss = total Face.hits ps)
    (doubleCorners : C ≤ total (·.doubles) ps + 2*total (·.triangleSides) ps + 6*t₃)
    (boundary : B + 8*D + 24 = 3*C + 6*t₃)
    (faces : 3*F + D = 12*G + 3*r + B) : F + 368 ≤ 129*D + 284*t₃ := by
  have localSum := sum_polygons ps
  rw [defect] at localSum
  have starSum := sum_stars ss
  rw [spoiled, irregularCorners, singles, wedges, hitsMatch] at starSum
  omega

/-- The coefficient 16/225 is 1/3150 below 1/14. -/
theorem four_point_coefficient (n F D t₃ t₄ : Nat)
    (bound : F + 368 ≤ 129*D + 284*t₃)
    (euler : F = 4*t₄ + D + 2*t₃ + 4)
    (pairs : n*(n-1) = 14*t₄ + 2*D + 6*t₃ + 6) :
    900*t₄ + 756 ≤ 64*(n*(n-1)) := by omega

theorem gap : (225-14*16)*3150 = 14*225 := by decide

end FourPointLines.WeightedPolygonSectors
