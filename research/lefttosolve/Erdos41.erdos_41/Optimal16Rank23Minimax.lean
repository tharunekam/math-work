module
prelude
public import Optimal16Rank23Parts00
public import Optimal16Rank23Parts01
public import Optimal16Rank23Parts02
public import Optimal16Rank23Parts03
public import Optimal16Rank23Parts04
public import Optimal16Rank23Parts05
public import Optimal16Rank23Parts06
public import Optimal16Rank23Parts07
public import Optimal16Rank23Parts08
public import Optimal16Rank23Parts09
public import Optimal16Rank23Parts10
public import Optimal16Rank23Parts11
public import Optimal16Rank23Parts12
public import Optimal16Rank23Parts13
public import Optimal16Rank23Parts14
public import Optimal16Rank23Parts15
@[expose] public section
namespace Erdos41.Optimal16Rank23Minimax
open PrefixTransplant Optimal16SuffixMinimax RootedFrontierPartition
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def row : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714,5497,6651,8735,10391,12012,13948,15939]
private def kids : List Nat := Optimal16Rank23Part00.kids ++ Optimal16Rank23Part01.kids ++ Optimal16Rank23Part02.kids ++ Optimal16Rank23Part03.kids ++ Optimal16Rank23Part04.kids ++ Optimal16Rank23Part05.kids ++ Optimal16Rank23Part06.kids ++ Optimal16Rank23Part07.kids ++ Optimal16Rank23Part08.kids ++ Optimal16Rank23Part09.kids ++ Optimal16Rank23Part10.kids ++ Optimal16Rank23Part11.kids ++ Optimal16Rank23Part12.kids ++ Optimal16Rank23Part13.kids ++ Optimal16Rank23Part14.kids ++ Optimal16Rank23Part15.kids ++ Optimal16Rank23Part16.kids ++ Optimal16Rank23Part17.kids ++ Optimal16Rank23Part18.kids ++ Optimal16Rank23Part19.kids ++ Optimal16Rank23Part20.kids ++ Optimal16Rank23Part21.kids ++ Optimal16Rank23Part22.kids ++ Optimal16Rank23Part23.kids ++ Optimal16Rank23Part24.kids ++ Optimal16Rank23Part25.kids ++ Optimal16Rank23Part26.kids ++ Optimal16Rank23Part27.kids ++ Optimal16Rank23Part28.kids ++ Optimal16Rank23Part29.kids ++ Optimal16Rank23Part30.kids ++ Optimal16Rank23Part31.kids ++ Optimal16Rank23Part32.kids ++ Optimal16Rank23Part33.kids ++ Optimal16Rank23Part34.kids ++ Optimal16Rank23Part35.kids ++ Optimal16Rank23Part36.kids ++ Optimal16Rank23Part37.kids ++ Optimal16Rank23Part38.kids ++ Optimal16Rank23Part39.kids ++ Optimal16Rank23Part40.kids ++ Optimal16Rank23Part41.kids ++ Optimal16Rank23Part42.kids ++ Optimal16Rank23Part43.kids ++ Optimal16Rank23Part44.kids ++ Optimal16Rank23Part45.kids ++ Optimal16Rank23Part46.kids
private def batch (xs : List Nat) : Prop :=
  Dead (strict 693 529) 17 6 (xs.map (fun x => x::seed))

private theorem merge (xs ys : List Nat) (left : batch xs) (right : batch ys) :
    batch (xs++ys) := by
  unfold batch at left right ⊢
  rw [List.map_append]
  exact @RootedFrontierPartition.append (strict 693 529) 17 6 _ _ left right

private theorem all_children : batch kids :=
  merge Optimal16Rank23Part00.kids _ Optimal16Rank23Part00.dead (merge Optimal16Rank23Part01.kids _ Optimal16Rank23Part01.dead (merge Optimal16Rank23Part02.kids _ Optimal16Rank23Part02.dead (merge Optimal16Rank23Part03.kids _ Optimal16Rank23Part03.dead (merge Optimal16Rank23Part04.kids _ Optimal16Rank23Part04.dead (merge Optimal16Rank23Part05.kids _ Optimal16Rank23Part05.dead (merge Optimal16Rank23Part06.kids _ Optimal16Rank23Part06.dead (merge Optimal16Rank23Part07.kids _ Optimal16Rank23Part07.dead (merge Optimal16Rank23Part08.kids _ Optimal16Rank23Part08.dead (merge Optimal16Rank23Part09.kids _ Optimal16Rank23Part09.dead (merge Optimal16Rank23Part10.kids _ Optimal16Rank23Part10.dead (merge Optimal16Rank23Part11.kids _ Optimal16Rank23Part11.dead (merge Optimal16Rank23Part12.kids _ Optimal16Rank23Part12.dead (merge Optimal16Rank23Part13.kids _ Optimal16Rank23Part13.dead (merge Optimal16Rank23Part14.kids _ Optimal16Rank23Part14.dead (merge Optimal16Rank23Part15.kids _ Optimal16Rank23Part15.dead (merge Optimal16Rank23Part16.kids _ Optimal16Rank23Part16.dead (merge Optimal16Rank23Part17.kids _ Optimal16Rank23Part17.dead (merge Optimal16Rank23Part18.kids _ Optimal16Rank23Part18.dead (merge Optimal16Rank23Part19.kids _ Optimal16Rank23Part19.dead (merge Optimal16Rank23Part20.kids _ Optimal16Rank23Part20.dead (merge Optimal16Rank23Part21.kids _ Optimal16Rank23Part21.dead (merge Optimal16Rank23Part22.kids _ Optimal16Rank23Part22.dead (merge Optimal16Rank23Part23.kids _ Optimal16Rank23Part23.dead (merge Optimal16Rank23Part24.kids _ Optimal16Rank23Part24.dead (merge Optimal16Rank23Part25.kids _ Optimal16Rank23Part25.dead (merge Optimal16Rank23Part26.kids _ Optimal16Rank23Part26.dead (merge Optimal16Rank23Part27.kids _ Optimal16Rank23Part27.dead (merge Optimal16Rank23Part28.kids _ Optimal16Rank23Part28.dead (merge Optimal16Rank23Part29.kids _ Optimal16Rank23Part29.dead (merge Optimal16Rank23Part30.kids _ Optimal16Rank23Part30.dead (merge Optimal16Rank23Part31.kids _ Optimal16Rank23Part31.dead (merge Optimal16Rank23Part32.kids _ Optimal16Rank23Part32.dead (merge Optimal16Rank23Part33.kids _ Optimal16Rank23Part33.dead (merge Optimal16Rank23Part34.kids _ Optimal16Rank23Part34.dead (merge Optimal16Rank23Part35.kids _ Optimal16Rank23Part35.dead (merge Optimal16Rank23Part36.kids _ Optimal16Rank23Part36.dead (merge Optimal16Rank23Part37.kids _ Optimal16Rank23Part37.dead (merge Optimal16Rank23Part38.kids _ Optimal16Rank23Part38.dead (merge Optimal16Rank23Part39.kids _ Optimal16Rank23Part39.dead (merge Optimal16Rank23Part40.kids _ Optimal16Rank23Part40.dead (merge Optimal16Rank23Part41.kids _ Optimal16Rank23Part41.dead (merge Optimal16Rank23Part42.kids _ Optimal16Rank23Part42.dead (merge Optimal16Rank23Part43.kids _ Optimal16Rank23Part43.dead (merge Optimal16Rank23Part44.kids _ Optimal16Rank23Part44.dead (merge Optimal16Rank23Part45.kids _ Optimal16Rank23Part45.dead (Optimal16Rank23Part46.dead))))))))))))))))))))))))))))))))))))))))))))))

private theorem start : Dead (strict 693 529) 16 7 [seed] :=
  step FrontierBitset.blocked (fun hp => FrontierBitset.blocked_excludes hp)
    (by decide +kernel) all_children

theorem lower {P : Nat → Prop} (hp : B3 P) (root : Supported P seed)
    (xs : List Nat) (hs : Supported P xs) (length : xs.length=7)
    (fits : RootedFrontier.Follows (strict 693 529) 16 seed xs) : False :=
  start hp seed (by simp) root xs hs length fits

set_option maxHeartbeats 0 in
theorem attained : row.take 16 = DepthSixteen395Upper.row ∧ row.length=23 ∧
    row.Pairwise (· < ·) ∧ B3 (fun x => x∈row) ∧
    (row.zipIdx.all (fun z => decide (529*z.1 ≤ 693*(z.2+1)^3)))=true ∧
    (row.zipIdx.any (fun z => decide (529*z.1 = 693*(z.2+1)^3)))=true := by
  refine ⟨by decide, by decide, by decide, SortedTripleMask.b3_of_pass row (by decide +kernel), by decide, by decide⟩
end Erdos41.Optimal16Rank23Minimax
#print axioms Erdos41.Optimal16Rank23Minimax.lower
#print axioms Erdos41.Optimal16Rank23Minimax.attained
