module
public import CoverageCore
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.NineModelCoordinates
open Catalogue

@[expose] def lookup {α : Type} [Inhabited α] {n : Nat} (table : List α) (i : Fin n) : α :=
  table.getD i.val default

abbrev Axial := Int × Int
@[expose] def tri (p q : Axial) : Int :=
  let u := p.1-q.1
  let v := p.2-q.2
  u*u+u*v+v*v

abbrev Quadratic := Int × Int
@[expose] def qadd (p q : Quadratic) : Quadratic := (p.1+q.1,p.2+q.2)
@[expose] def qsub (p q : Quadratic) : Quadratic := (p.1-q.1,p.2-q.2)
@[expose] def qmul (p q : Quadratic) : Quadratic := (p.1*q.1+3*p.2*q.2,p.1*q.2+p.2*q.1)
abbrev QuadraticPoint := Quadratic × Quadratic
@[expose] def eqTri (p q : QuadraticPoint) : Quadratic :=
  let u := qsub p.1 q.1
  let v := qsub p.2 q.2
  qadd (qsub (qmul u u) (qmul u v)) (qmul v v)

@[expose] def circularStep (a b : Nat) : Nat := min ((a+9-b)%9) ((b+9-a)%9)

@[expose] def middlePoint : Fin 9 → Axial := lookup [(1, 0), (-2, 1), (-1, 3), (0, 2), (0, 0), (-2, 2), (0, 1), (-1, 2), (-1, 1)]
@[expose] def middleLength : Fin 4 → Int := lookup [7, 3, 1, 4]

theorem middle_edges : ∀ i j : Fin 9, i < j →
    tri (middlePoint i) (middlePoint j) =
      middleLength (packed 9 (codes (5521 : Id)) i j) := by decide

theorem middle_original_sites : ∀ i j : Fin 9, middlePoint i = middlePoint j → i = j := by decide
theorem middle_original_lengths : ∀ i j : Fin 4, middleLength i = middleLength j → i = j := by decide

@[expose] def nonagonPoint : Fin 9 → Nat := lookup [0, 3, 6, 1, 2, 4, 7, 8, 5]
@[expose] def nonagonLength : Fin 4 → Nat := lookup [3, 1, 2, 4]

theorem nonagon_edges : ∀ i j : Fin 9, i < j →
    circularStep (nonagonPoint i) (nonagonPoint j) =
      nonagonLength (packed 9 (codes (5522 : Id)) i j) := by decide

theorem nonagon_original_sites : ∀ i j : Fin 9, nonagonPoint i = nonagonPoint j → i = j := by decide
theorem nonagon_original_lengths : ∀ i j : Fin 4, nonagonLength i = nonagonLength j → i = j := by decide

@[expose] def threeTrianglesPoint : Fin 9 → QuadraticPoint := lookup [((1, 0), (0, 0)), ((1, -1), (0, 0)), ((-2, 1), (0, 0)), ((0, 0), (1, 0)), ((-1, 0), (-1, 0)), ((2, -1), (2, -1)), ((0, 0), (-2, 1)), ((-1, 1), (-1, 1)), ((0, 0), (1, -1))]
@[expose] def threeTrianglesLength : Fin 4 → Quadratic := lookup [(3, 0), (12, -6), (6, -3), (21, -12)]

theorem threeTriangles_edges : ∀ i j : Fin 9, i < j →
    eqTri (threeTrianglesPoint i) (threeTrianglesPoint j) =
      threeTrianglesLength (packed 9 (codes (5523 : Id)) i j) := by decide

theorem threeTriangles_original_sites : ∀ i j : Fin 9, threeTrianglesPoint i = threeTrianglesPoint j → i = j := by decide
theorem threeTriangles_original_lengths : ∀ i j : Fin 4, threeTrianglesLength i = threeTrianglesLength j → i = j := by decide

@[expose] def leftPoint : Fin 9 → Axial := lookup [(2, 0), (1, 2), (-1, 2), (0, 0), (-1, 1), (1, 0), (0, 2), (1, 1), (0, 1)]
@[expose] def leftLength : Fin 4 → Int := lookup [3, 7, 4, 1]

theorem left_edges : ∀ i j : Fin 9, i < j →
    tri (leftPoint i) (leftPoint j) =
      leftLength (packed 9 (codes (5524 : Id)) i j) := by decide

theorem left_original_sites : ∀ i j : Fin 9, leftPoint i = leftPoint j → i = j := by decide
theorem left_original_lengths : ∀ i j : Fin 4, leftLength i = leftLength j → i = j := by decide

end Erdos132.Coverage.NineModelCoordinates
#print axioms Erdos132.Coverage.NineModelCoordinates.middle_edges
#print axioms Erdos132.Coverage.NineModelCoordinates.middle_original_sites
#print axioms Erdos132.Coverage.NineModelCoordinates.middle_original_lengths
#print axioms Erdos132.Coverage.NineModelCoordinates.nonagon_edges
#print axioms Erdos132.Coverage.NineModelCoordinates.nonagon_original_sites
#print axioms Erdos132.Coverage.NineModelCoordinates.nonagon_original_lengths
#print axioms Erdos132.Coverage.NineModelCoordinates.threeTriangles_edges
#print axioms Erdos132.Coverage.NineModelCoordinates.threeTriangles_original_sites
#print axioms Erdos132.Coverage.NineModelCoordinates.threeTriangles_original_lengths
#print axioms Erdos132.Coverage.NineModelCoordinates.left_edges
#print axioms Erdos132.Coverage.NineModelCoordinates.left_original_sites
#print axioms Erdos132.Coverage.NineModelCoordinates.left_original_lengths
