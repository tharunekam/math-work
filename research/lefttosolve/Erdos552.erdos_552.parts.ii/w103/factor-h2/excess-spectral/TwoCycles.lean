import Std

/-! Two cycle components are impossible at excess two for every even
regular degree at least six. This is the arithmetic implication of the
row, balance, period and odd-internal-neighbor constraints. -/
namespace Ramsey552.TwoCycles

/-- The rows on two cycles of lengths a<b have diagonal entries u,v and
cross entries x,y. The large cycle has at most one neighbor in the smaller
cycle, giving y≤1. -/
theorem degree_four (k a b u v x y : Int)
    (positive : 0<a) (bound : 0≤y ∧ y≤1)
    (order : a+b=k*k-k+3) (odd_order : (a+b)%2=1)
    (balance : a*x=b*y) (row1 : u+x=k) (row2 : v+y=k)
    (large_moment : x*y+v*v=b+k-3) (odd_diagonal : a%2=1→u=0 ∨ u=2) : k=4 := by
  by_cases empty : y=0
  · rw [empty,Int.mul_zero,Int.zero_add] at large_moment
    have e : v=k := by omega
    rw [e] at large_moment;omega
  · have singleton : y=1 := by omega
    rw [singleton,Int.mul_one] at balance large_moment
    have high : v=k-1 := by omega
    rw [high] at large_moment
    have length : a=2*k-x-1 := by grind
    have odd : a%2=1 := by
      by_cases even : a%2=0
      · rw [←balance,Int.add_emod,Int.mul_emod,even] at odd_order
        omega
      · omega
    rcases odd_diagonal odd with none|two
    · have t : x=k := by omega
      rw [t] at length balance
      grind
    · have t : x=k-2 := by omega
      rw [t] at length balance
      grind

#print axioms degree_four
end Ramsey552.TwoCycles
