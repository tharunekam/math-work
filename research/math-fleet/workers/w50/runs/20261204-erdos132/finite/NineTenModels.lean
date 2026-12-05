import TriangularModels

/-! Unordered distance counts for the finite configurations used in the proof of
Erdős 132 at nine and ten sites. Each computation uses kernel reduction. -/
namespace Erdos132.NineTenModels
open TriangularModels

def leftNine : List Point :=
  [(0,0),(1,0),(2,0),(-1,1),(0,1),(1,1),(-1,2),(0,2),(1,2)]

def middleNine : List Point :=
  [(0,0),(1,0),(-2,1),(-1,1),(0,1),(-2,2),(-1,2),(0,2),(-1,3)]

def ten : List Point := (triangular.erase (0,1)).erase (0,3)

theorem left_spectrum : leftNine.Nodup ∧ leftNine.length = 9 ∧
    (distances leftNine).length = 36 ∧
    counts leftNine [1,3,4,7] = [16,9,7,4] := by decide

theorem middle_spectrum : middleNine.Nodup ∧ middleNine.length = 9 ∧
    (distances middleNine).length = 36 ∧
    counts middleNine [1,3,4,7] = [15,9,6,6] := by decide

theorem ten_spectrum : ten.Nodup ∧ ten.length = 10 ∧
    (distances ten).length = 45 ∧
    counts ten [1,3,4,7,9] = [18,11,9,6,1] := by decide

/-- `(a,b)` represents the real quadratic integer `a + b * √3`. -/
abbrev Quadratic := Int × Int

private def addQ (p q : Quadratic) : Quadratic := (p.1+q.1, p.2+q.2)
private def subQ (p q : Quadratic) : Quadratic := (p.1-q.1, p.2-q.2)
private def mulQ (p q : Quadratic) : Quadratic :=
  (p.1*q.1+3*p.2*q.2, p.1*q.2+p.2*q.1)

/-- Coordinates in a unit basis at 120°. The three equilateral radial axes
are the two basis vectors and the negative of their sum. -/
private abbrev Axial := Quadratic × Quadratic

private def orbit (r : Quadratic) : List Axial :=
  [(r,(0,0)),((0,0),r),(subQ (0,0) r,subQ (0,0) r)]

private def exotic : List Axial := orbit (1,0) ++ orbit (1,-1) ++ orbit (-2,1)

private def exoticDistSq (p q : Axial) : Quadratic :=
  let u := subQ p.1 q.1
  let v := subQ p.2 q.2
  addQ (subQ (mulQ u u) (mulQ u v)) (mulQ v v)

private def exoticDistances : List Axial → List Quadratic
  | [] => []
  | p :: ps => ps.map (exoticDistSq p) ++ exoticDistances ps

theorem exotic_spectrum : exotic.Nodup ∧ exotic.length = 9 ∧
    (exoticDistances exotic).length = 36 ∧
    ([(21,-12),(6,-3),(12,-6),(3,0)] : List Quadratic).map
      (fun q => (exoticDistances exotic).count q) = [6,18,6,6] := by decide

end Erdos132.NineTenModels

#print axioms Erdos132.NineTenModels.left_spectrum
#print axioms Erdos132.NineTenModels.middle_spectrum
#print axioms Erdos132.NineTenModels.ten_spectrum
#print axioms Erdos132.NineTenModels.exotic_spectrum
