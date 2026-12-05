import FamilySpec

namespace EricksonFamily.FourSix

def Layout (n k : Nat) : Prop :=
  ∃ a b : Nat, 4*a+6*b≤n ∧ k+3*a+8*b=triangle n

private theorem next_triangle (k : Nat) : ∃ n r : Nat, 0<n ∧ r<n ∧ k+r=triangle n := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨n,r,pos,lt,eq⟩ := ih
    by_cases zero : r=0
    · refine ⟨n+1,n-1,by omega,by omega,?_⟩
      rw [triangle_succ]
      omega
    · exact ⟨n,r-1,pos,by omega,by omega⟩

/-- A nonnegative 3,8 decomposition in which the number of four-blocks is bounded. -/
theorem efficient {r : Nat} (enough : 14≤r) :
    ∃ a b : Nat, 3*a+8*b=r ∧ 4*(4*a+6*b)≤3*r+49 := by
  let a := (3*r)%8
  let b := (r-3*a)/8
  have small : a≤7 := by dsimp [a]; omega
  have room : 3*a≤r := by
    by_cases large : 21≤r
    · omega
    · have casesR : r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 := by omega
      dsimp [a]
      rcases casesR with h | h | h | h | h | h | h <;> subst r <;> decide
  have repr : 3*a+8*b=r := by dsimp [a,b] at *; omega
  exact ⟨a,b,repr,by omega⟩

/-- With only four- and six-point blocks, every sufficiently large internal
palette count is realizable. The threshold here comes from the explicit estimate. -/
theorem tail {k : Nat} (high : 3404≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,_,lt,eq⟩ := next_triangle k
  have big : 84≤n := by
    apply Classical.byContradiction
    intro no
    have bound := Nat.mul_le_mul (show n≤83 by omega) (show n-1≤82 by omega)
    change n*(n-1)≤6806 at bound
    unfold triangle at eq
    omega
  by_cases near : 14≤r
  · obtain ⟨a,b,repr,space⟩ := efficient near
    exact ⟨n,a,b,by omega,by omega⟩
  · obtain ⟨a,b,repr,space⟩ := efficient (show 14≤r+n by omega)
    refine ⟨n+1,a,b,by omega,?_⟩
    rw [triangle_succ]
    omega

end EricksonFamily.FourSix
