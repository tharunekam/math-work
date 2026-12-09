prelude
import FiniteSidonCertificate

namespace DenseSidon.FiniteCertificate
open DenseSidon.Greedy

def witness : List Nat := [1,2,6,15,77,101,180,250,269,289,366,414,425,472,478,505,34268,34883,34913,35281,35423,35714,36619,36687,37016,37101,37814,37977,38015,38229,38758,39378,39438,39642,40071,41122,41559,41985,42402,42557,42973,43320,43632,44189,44232,44509,44962,44965,45515,45699,46254,47048,47152,47332,47890,48213,48351,48772,48877,48895,49428,49464,50047,50390,50771,51203,51481,51787,51868,52189,52252,52360,53163,53186,53849,53859,54156,54615,55135,55734,55885,56042,56352,56816,56894,57151,57294,57783,58100,58285,58478,58648,59239,59335,59596,59820,60231,60263,60345,60912,60986,61818,62172,62876,63192,63326,63536,63654,64112,64167,64676,64741,64872,65222,65320,65460]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem unique_sums :
    increasing ((pairSums witness).mergeSort (fun a b => decide (a≤b)))=true := by decide

theorem four_checkpoint_sidon : Sidon (fun x => x∈witness) :=
  sidon_of_pairSums (nodup_of_test _ unique_sums)

def prefixCount (N : Nat) := (witness.filter (fun x => decide (x≤N))).length

theorem first_four_counts : prefixCount 2=2 ∧ prefixCount 16=4 ∧
    prefixCount 512=16 ∧ prefixCount 65536=116 := by decide

theorem first_four_degrees :
    2^(4-2) ≤ (prefixCount 2)^(2*4) ∧ 16^(8-2) ≤ (prefixCount 16)^(2*8) ∧
    512^(12-2) ≤ (prefixCount 512)^(2*12) ∧
    65536^(14-2) ≤ (prefixCount 65536)^(2*14) := by
  obtain ⟨a,b,c,d⟩ := first_four_counts
  rw [a,b,c,d]
  decide

end DenseSidon.FiniteCertificate
#print axioms DenseSidon.FiniteCertificate.four_checkpoint_sidon
#print axioms DenseSidon.FiniteCertificate.first_four_counts
#print axioms DenseSidon.FiniteCertificate.first_four_degrees
