module
prelude
public import Optimal16SuffixMinimax
public import RootedFrontierPartition
@[expose] public section
namespace Erdos41.Optimal16Rank22Part21
open Optimal16SuffixMinimax RootedFrontierPartition
def kids : List Nat := [6254,6257,6263,6265,6267]
private def book : List (List (List Nat)) := [[[6967,7041,7182,7408],[6970,7044,7185,7411],[7050,7417],[6423,7052,7193,7419],[6425,6980,7054,7195,7421]],[[],[8683],[],[8714],[],[],[],[8717],[8692],[8723],[],[],[],[8725],[8447],[],[8696],[],[8727]],[[],[],[],[],[],[],[],[],[]],[],[]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem dead : Dead (strict 2041 1600) 17 5 (kids.map (fun x => x::seed)) :=
  of_run book (fun hp => FrontierBitset.blocked_excludes hp) (by decide +kernel) (by decide)
end Erdos41.Optimal16Rank22Part21

#print axioms Erdos41.Optimal16Rank22Part21.dead
