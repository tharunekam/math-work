import Lean.Elab.Tactic.Omega

namespace Erdos132.MiddleDegreeArithmetic

theorem at_vertex {outer inner sent received : Nat}
    (outer_four : outer ≤ 4) (inner_two : inner ≤ 2)
    (three : outer = 3 → inner ≤ 1) (four : outer = 4 → inner = 0)
    (middle : outer ≤ sent + 2) (path_degree : sent + received ≤ 2)
    (receives : 0 < received → inner = 0) :
    2 * outer + inner + received ≤ 6 + sent := by
  omega

theorem sum_bound {outerDegreeSum innerDegreeSum innerCount outerCount directedEdges : Nat}
    (charge : 2 * outerDegreeSum + innerDegreeSum ≤ 6 * outerCount)
    (inner_degree : innerDegreeSum = 2 * innerCount)
    (accounting : directedEdges = outerDegreeSum + 2 * innerDegreeSum) :
    directedEdges ≤ 3 * (outerCount + innerCount) := by
  omega

#print axioms Erdos132.MiddleDegreeArithmetic.at_vertex
#print axioms Erdos132.MiddleDegreeArithmetic.sum_bound
end Erdos132.MiddleDegreeArithmetic
