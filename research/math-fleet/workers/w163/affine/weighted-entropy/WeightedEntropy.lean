import Std
namespace W163.WeightedEntropy
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def maxima : List Nat :=
  [554203865279830510491570579913803904,
   357486541015272612745139643489340000,
   254166394310311488993353463750250000,
   192473550848291514755908734203125000,
   141683082982036591188188789065350000,
   133264526644924586536956246974452320,
   138711838649395396797412437732796800,
   130048146334885939472967341793177600]

-- Exact integer consequences of the independently enumerated local maxima.
theorem weightedTable :
    (maxima.zipIdx.all fun (j,r) => decide (j * 70^r ≤ 127714^7 * 57^r)) = true := by
  decide

theorem slopePositive : (70 : Nat) * 3^4 < 57 * 4^4 := by decide

def factorNum (a b : Nat) : Nat := b^4 - 2*a^2*(b-a)^2
def threeNum (a b c d e f : Nat) : Nat :=
  factorNum a b * factorNum c d * factorNum e f
def threeDen (b d f : Nat) : Nat := b^4 * d^4 * f^4

-- Compare without truncated subtraction.
theorem weightedFactor :
    (1000 : Nat) * threeNum 22797 87538 2592 24102 1296 17289 * 93066^4
    < 901 * threeDen 87538 24102 17289 * 93066^4
      + 1000 * 288 * 162^4 * threeDen 87538 24102 17289 := by decide

theorem unweightedFactor :
    (1000 : Nat) * threeNum 127 448 4 33 2 23 * 484^4
    < 886 * threeDen 448 33 23 * 484^4
      + 1000 * 288 * threeDen 448 33 23 := by decide

theorem tiltedLogComparison :
    (127714 : Nat)^200 * 57^163 * 4^652 * 901^50
    < 2^2008 * 256^200 * 70^163 * 3^652 * 1000^50 := by decide

theorem originalLogComparison :
    (1257 : Nat)^200 * 5^163 * 886^50
    < 2^2008 * 6^163 * 1000^50 := by decide

theorem deviationWeight (d : Nat) (hd : d ≤ 4) :
    (3 : Nat)^d * 4^(4-d) > 0 := by
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

#print axioms weightedTable
#print axioms slopePositive
#print axioms weightedFactor
#print axioms unweightedFactor
#print axioms tiltedLogComparison
#print axioms originalLogComparison
#print axioms deviationWeight
end W163.WeightedEntropy
