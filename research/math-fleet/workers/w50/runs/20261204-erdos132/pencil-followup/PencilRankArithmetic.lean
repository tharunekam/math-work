module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
public section

namespace Erdos132.PencilRankArithmetic

/-- Count ordered pairs in three frequent distance rows, those touching the
two centres, and those wholly contained in a common support. -/
theorem three_rows {n c total central restricted : Nat}
    (frequent : 3*(2*n+2)≤total) (cover : total≤central+restricted)
    (incident : central≤4*n) (rank : restricted≤3*(2*c)) :
    n+3 ≤ 3*c := by omega

/-- Two frequent unordered rows under the two-centre incidence bound. -/
theorem two_rows {n c total central restricted : Nat}
    (frequent : 2*(n+1)≤total) (cover : total≤central+restricted)
    (incident : central+1≤n+8) (rank : restricted≤2*c) :
    n ≤ 2*c+5 := by omega

/-- Replacing colour rank with the support and coefficient bounds. -/
theorem three_support {n k K c s : Nat} (charge : n+3≤3*(c*s))
    (support : s≤4*k*K) : n+3≤12*c*k*K := by
  have bound := Nat.le_trans charge (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left c support))
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,show (12:Nat)=3*4 from rfl] using bound

/-- At fixed upper bound on rarity, the discrete spectral product forbids a
strictly larger ratio of site count to distinct distances plus one. -/
theorem sparse_obstruction {n d R cap : Nat} (global : n≤1+R*(d+1))
    (bounded : R≤cap) : n < (cap+3)*(d+1) := by
  have h := Nat.mul_le_mul_right (d+1) bounded
  rw [Nat.add_mul]
  omega

end Erdos132.PencilRankArithmetic
#print axioms Erdos132.PencilRankArithmetic.three_rows
#print axioms Erdos132.PencilRankArithmetic.two_rows
#print axioms Erdos132.PencilRankArithmetic.three_support
#print axioms Erdos132.PencilRankArithmetic.sparse_obstruction
