import CoprimeSquareRows

namespace SunA154258.NineFibonacciResiduals
open CoprimeSquareRows

def offsets : List ℕ := [2,6,12,20,28,54,60,62,80]
private def rows : List Item := [⟨2,4,3⟩,⟨6,3,4⟩,⟨12,6,4⟩,⟨20,8,3⟩,⟨28,6,5⟩,⟨54,9,5⟩,⟨60,2,6⟩,⟨62,4,6⟩,⟨80,8,6⟩]

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem separated : separatedCheck 10 offsets=true := by decide +kernel
private theorem bounded : sizesCheck 10 offsets=true := by decide +kernel
private theorem index_data : indexCheck 5 rows=true := by decide +kernel
private theorem same_offsets : rows.map Item.d=offsets := by decide +kernel

theorem pairwise_coprime {m a b : ℕ} (pm : m.Prime) (large : 10<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).Coprime (m*m-b) :=
  CoprimeSquareRows.coprime separated bounded pm large am bm ne

theorem distinct_least_factors {m a b : ℕ} (pm : m.Prime) (large : 10<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).minFac ≠ (m*m-b).minFac :=
  CoprimeSquareRows.distinct_least_factors separated bounded pm large am bm ne

theorem admissible_residual {m a : ℕ} (pm : m.Prime) (large : 10<m) (am : a∈offsets) :
    1<m*m-a ∧ Odd (m*m-a) ∧ ∃ i j : ℕ, 1<i ∧ 1<j ∧
      (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ (m*m-a)+Nat.fib i+(Nat.fib j)^2=m*m+5 := by
  apply CoprimeSquareRows.admissible_residual index_data (cut:=10) _ pm large (by omega)
  · simpa only [same_offsets] using bounded
  · simpa only [same_offsets] using am

#print axioms pairwise_coprime
#print axioms distinct_least_factors
#print axioms admissible_residual
end SunA154258.NineFibonacciResiduals
