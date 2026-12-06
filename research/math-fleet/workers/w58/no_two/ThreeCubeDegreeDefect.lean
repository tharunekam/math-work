import EmptySquareRungs

open scoped BigOperators

namespace MathFleet.W58.ThreeCubeDegreeDefect

open EmptySquareRungs

def count3 (e : Fin 12 → Bool) (a b c : Fin 12) : ℕ :=
  (if e a then 1 else 0) + (if e b then 1 else 0) + (if e c then 1 else 0)

/-- The incident slots at the eight binary vertices, with the axis-major
indexing of EmptySquareRungs.faceCount. -/
def vertexDegree (e : Fin 12 → Bool) (x : Fin 8) : ℕ :=
  match x.val with
  | 0 => count3 e 0 4 8
  | 1 => count3 e 0 5 9
  | 2 => count3 e 1 4 10
  | 3 => count3 e 1 5 11
  | 4 => count3 e 2 6 8
  | 5 => count3 e 2 7 9
  | 6 => count3 e 3 6 10
  | _ => count3 e 3 7 11

def degreeCount (e : Fin 12 → Bool) (d : ℕ) : ℕ :=
  ∑ x : Fin 8, if vertexDegree e x = d then 1 else 0

def oneFaceCount (e : Fin 12 → Bool) : ℕ :=
  ∑ f : Fin 6, if faceCount e f = 1 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem q3_degree_defect :
    ∀ e : Fin 12 → Bool,
      (∀ f : Fin 6, faceCount e f ≤ 3) →
      5 * degreeCount e 1 + 6 * degreeCount e 3 ≤
        2 * degreeCount e 2 + 14 * oneFaceCount e + 28 * twoFaceCount e := by
  decide +kernel

theorem averaging_polynomial (d n : ℝ) :
    15 * d * (n-d) * (n-d-1) - 6 * d * (d-1) * (n-d) +
        6 * d * (d-1) * (d-2) =
      d * (3*n^2 + 3*(3*d-2*n)^2 - 9*(n+d) + 12) := by
  ring

#print axioms q3_degree_defect
#print axioms averaging_polynomial

end MathFleet.W58.ThreeCubeDegreeDefect
