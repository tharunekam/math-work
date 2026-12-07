prelude
import Init.Omega

namespace MaximalProjectionDegrees

/-- Every projected plane has nine ordinary quotient points, each of degree three.
The remaining four points have degrees three times their positive weights. -/
theorem plane_disjoint_count (weight commonLine disjoint byPoint : Nat)
    (incidences : byPoint + 4 = 3 * weight + 18)
    (neighbors : byPoint + disjoint = 71 + 3 * commonLine) :
    disjoint + 3 * weight = 57 + 3 * commonLine := by omega

theorem plane_disjoint_multiple_three (weight commonLine disjoint : Nat)
    (count : disjoint + 3 * weight = 57 + 3 * commonLine) :
    ∃ k, disjoint = 3*k ∧ k + weight = 19 + commonLine := by
  refine ⟨19 + commonLine - weight, ?_⟩
  omega

/-- A nonpivot host of weight twenty-three must share all four tangent lines
and meet every other projected plane. -/
theorem plane_weight_bound_and_endpoint (weight commonLine disjoint : Nat)
    (count : disjoint + 3*weight = 57 + 3*commonLine) (tangents : commonLine ≤ 4) :
    weight ≤ 23 ∧ (weight = 23 → commonLine = 4 ∧ disjoint = 0) := by omega

theorem triple_tangent_weight_bound (weight commonLine disjoint : Nat)
    (count : disjoint + 3*weight = 57 + 3*commonLine) (tangents : commonLine ≤ 2) :
    weight ≤ 21 := by omega

/-- Here squares is the sum of squared weights away from the maximal short.
The other variables count unordered pairs of projected planes. -/
theorem global_weight_square_identity (squares commonLine disjoint : Nat)
    (neighbors : 2*disjoint + 9*squares = 4104 + 6*commonLine)
    (tangents : commonLine ≤ 144) :
    squares ≤ 552 ∧ (squares = 552 → commonLine = 144 ∧ disjoint = 0) := by omega

/-- Refinement by the number of triple tangent lines. Their incident triples of
planes are disjoint, and each loses two of the four possible neighbors. -/
theorem triple_line_deficit (squares tripleLines commonLine disjoint : Nat)
    (neighbors : 2*disjoint + 9*squares = 4104 + 6*commonLine)
    (tangents : 2*commonLine + 6*tripleLines ≤ 288) :
    squares + 2*tripleLines ≤ 552 := by omega

/-- A low-deficit tangent graph would have at most four exceptional vertices.
The separate finite neighborhood argument excludes every such assignment. -/
theorem shared_line_and_square_bounds (commonLine deficit squares disjoint : Nat)
    (degree_sum : 2*commonLine + deficit = 288) (exceptional : 4 < deficit)
    (neighbors : 2*disjoint + 9*squares = 4104 + 6*commonLine) :
    commonLine ≤ 141 ∧ squares ≤ 550 ∧ (squares = 550 → commonLine = 141 ∧ disjoint = 0) := by omega

end MaximalProjectionDegrees
