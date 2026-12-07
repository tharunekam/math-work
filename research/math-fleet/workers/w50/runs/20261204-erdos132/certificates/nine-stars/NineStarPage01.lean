import NineStarBudget

namespace Erdos132.NineStarPage01
open Erdos132.NineStarBudget (Test)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def tests : List Test := [
  ⟨[0,0,1,0,0],[6,6,0,9,13],[[1,2,3,2,0],[1,2,3,2,0],[4,2,0,1,0],[0,2,3,3,0],[3,1,1,1,1],[3,1,1,1,1],[2,0,1,1,2],[2,1,2,1,1],[2,2,1,2,0],[2,2,1,2,0],[1,2,2,2,0],[2,1,2,1,1],[1,2,2,2,0]]⟩
]

theorem all_checked : tests.all Test.checked = true := by decide +kernel

theorem excludes {r : Test} (mem : r ∈ tests) {i j k l : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<r.profiles.length) :
    ¬∀ q, r.star i q+r.star j q+r.star k q+r.star l q ≤ r.room.getD q 0 :=
  r.excludes (List.all_eq_true.mp all_checked r mem) ij jk kl last

end Erdos132.NineStarPage01
#print axioms Erdos132.NineStarPage01.all_checked
#print axioms Erdos132.NineStarPage01.excludes
