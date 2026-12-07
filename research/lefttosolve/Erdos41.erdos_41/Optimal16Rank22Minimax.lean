module
prelude
public import Optimal16Rank22Branches0
public import Optimal16Rank22Branches1
public import Optimal16Rank22Branches2
public import Optimal16Rank22Branches3
@[expose] public section
namespace Erdos41.Optimal16Rank22Minimax
open PrefixTransplant Optimal16SuffixMinimax RootedFrontierPartition
def row : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714,4858,7339,8052,10205,11628,13564]

private def kids : List Nat := Optimal16Rank22Part00.kids ++ Optimal16Rank22Part01.kids ++ Optimal16Rank22Part02.kids ++ Optimal16Rank22Part03.kids ++ Optimal16Rank22Part04.kids ++ Optimal16Rank22Part05.kids ++ Optimal16Rank22Part06.kids ++ Optimal16Rank22Part07.kids ++ Optimal16Rank22Part08.kids ++ Optimal16Rank22Part09.kids ++ Optimal16Rank22Part10.kids ++ Optimal16Rank22Part11.kids ++ Optimal16Rank22Part12.kids ++ Optimal16Rank22Part13.kids ++ Optimal16Rank22Part14.kids ++ Optimal16Rank22Part15.kids ++ Optimal16Rank22Part16.kids ++ Optimal16Rank22Part17.kids ++ Optimal16Rank22Part18.kids ++ Optimal16Rank22Part19.kids ++ Optimal16Rank22Part20.kids ++ Optimal16Rank22Part21.kids
set_option maxRecDepth 32768 in
private theorem all_children : Dead (strict 2041 1600) 17 5 (kids.map (fun x => x::seed)) := by
  simp only [kids, List.map_append]
  apply append Optimal16Rank22Part00.dead
  apply append Optimal16Rank22Part01.dead
  apply append Optimal16Rank22Part02.dead
  apply append Optimal16Rank22Part03.dead
  apply append Optimal16Rank22Part04.dead
  apply append Optimal16Rank22Part05.dead
  apply append Optimal16Rank22Part06.dead
  apply append Optimal16Rank22Part07.dead
  apply append Optimal16Rank22Part08.dead
  apply append Optimal16Rank22Part09.dead
  apply append Optimal16Rank22Part10.dead
  apply append Optimal16Rank22Part11.dead
  apply append Optimal16Rank22Part12.dead
  apply append Optimal16Rank22Part13.dead
  apply append Optimal16Rank22Part14.dead
  apply append Optimal16Rank22Part15.dead
  apply append Optimal16Rank22Part16.dead
  apply append Optimal16Rank22Part17.dead
  apply append Optimal16Rank22Part18.dead
  apply append Optimal16Rank22Part19.dead
  apply append Optimal16Rank22Part20.dead
  exact Optimal16Rank22Part21.dead

set_option maxRecDepth 32768 in
private theorem start : Dead (strict 2041 1600) 16 6 [seed] :=
  step FrontierBitset.blocked (fun hp => FrontierBitset.blocked_excludes hp)
    (by decide +kernel) all_children

theorem lower {P : Nat → Prop} (hp : B3 P) (root : Supported P seed)
    (xs : List Nat) (hs : Supported P xs) (length : xs.length=6)
    (fits : RootedFrontier.Follows (strict 2041 1600) 16 seed xs) : False :=
  start hp seed (by simp) root xs hs length fits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem attained : row.take 16 = DepthSixteen395Upper.row ∧ row.length=22 ∧
    row.Pairwise (· < ·) ∧ B3 (fun x => x∈row) ∧
    (row.zipIdx.all (fun z => decide (1600*z.1 ≤ 2041*(z.2+1)^3)))=true ∧
    (row.zipIdx.any (fun z => decide (1600*z.1 = 2041*(z.2+1)^3)))=true := by
  refine ⟨by decide, by decide, by decide, SortedTripleMask.b3_of_pass row (by decide +kernel), by decide, by decide⟩

end Erdos41.Optimal16Rank22Minimax
#print axioms Erdos41.Optimal16Rank22Minimax.lower
#print axioms Erdos41.Optimal16Rank22Minimax.attained
