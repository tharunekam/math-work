module
prelude
public import ThreeInsertionWitnesses

@[expose] public section
namespace Erdos41.UnitTwentyTripleCoverage
open ThreeInsertionWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 65536

def first : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
def second : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]

theorem first_cover : covered first 9262 := by decide +kernel
theorem second_cover : covered second 9262 := by decide +kernel
theorem first_pairs : (pairSums first).Nodup := by decide +kernel
theorem second_pairs : (pairSums second).Nodup := by decide +kernel

theorem all_sites (row : List Nat) (which : row=first ∨ row=second) (x : Nat) (small : x≤9261) :
    ∃ss : List Nat,ss.Nodup ∧ 3≤ss.length ∧
      ∀s∈ss,∃a∈row,∃b∈row,∃c∈row,∃d∈row,∃e∈row,
        s=a+b ∧ x+s=c+d+e := by
  rcases which with rfl|rfl
  · exact at_site first 9262 x (by omega) first_pairs first_cover
  · exact at_site second 9262 x (by omega) second_pairs second_cover

theorem sharp_first : hits (FrontierBitset.old3 first) 8856 (pairSums first)
    =[3770,204,7189] := by decide +kernel

theorem sharp_second : hits (FrontierBitset.old3 second) 9084 (pairSums second)
    =[6582,7826,792] ∧ hits (FrontierBitset.old3 second) 9161 (pairSums second)
    =[2723,563,167] := by decide +kernel

end Erdos41.UnitTwentyTripleCoverage
#print axioms Erdos41.UnitTwentyTripleCoverage.all_sites
#print axioms Erdos41.UnitTwentyTripleCoverage.sharp_first
#print axioms Erdos41.UnitTwentyTripleCoverage.sharp_second
