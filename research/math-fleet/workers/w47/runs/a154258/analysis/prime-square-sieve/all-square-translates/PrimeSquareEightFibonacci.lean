import CoprimeSquareRows

namespace SunA154258.EightFibonacciResiduals
open CoprimeSquareRows

def offsets : List ℕ := [78,96,112,168,180,222,240,384]
private def rows : List Item := [⟨78,10,5⟩,⟨96,11,4⟩,⟨112,11,5⟩,⟨168,2,7⟩,⟨180,7,7⟩,⟨222,10,7⟩,⟨240,13,4⟩,⟨384,14,4⟩]

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem separated : separatedCheck 20 offsets=true := by decide +kernel
private theorem bounded : sizesCheck 20 offsets=true := by decide +kernel
private theorem index_data : indexCheck 2 rows=true := by decide +kernel
private theorem same_offsets : rows.map Item.d=offsets := by decide +kernel

theorem pairwise_coprime {m a b : ℕ} (pm : m.Prime) (large : 20<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).Coprime (m*m-b) :=
  CoprimeSquareRows.coprime separated bounded pm large am bm ne

theorem distinct_least_factors {m a b : ℕ} (pm : m.Prime) (large : 20<m)
    (am : a∈offsets) (bm : b∈offsets) (ne : a≠b) : (m*m-a).minFac ≠ (m*m-b).minFac :=
  CoprimeSquareRows.distinct_least_factors separated bounded pm large am bm ne

theorem admissible_residual {m a : ℕ} (pm : m.Prime) (large : 20<m) (am : a∈offsets) :
    1<m*m-a ∧ Odd (m*m-a) ∧ ∃ i j : ℕ, 1<i ∧ 1<j ∧
      (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ (m*m-a)+Nat.fib i+(Nat.fib j)^2=m*m+2 := by
  apply CoprimeSquareRows.admissible_residual index_data (cut:=20) _ pm large (by omega)
  · simpa only [same_offsets] using bounded
  · simpa only [same_offsets] using am

#print axioms pairwise_coprime
#print axioms distinct_least_factors
#print axioms admissible_residual
end SunA154258.EightFibonacciResiduals
