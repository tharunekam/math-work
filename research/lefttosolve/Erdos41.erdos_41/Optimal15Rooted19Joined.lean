module
prelude
public import Optimal15Split

@[expose] public section
namespace Erdos41.Optimal15Rooted.Shard19
set_option maxHeartbeats 20000000
set_option maxRecDepth 32768

private def deadline (i : Nat) := (6379*i^3-1)/5832
private def childDies (x : Nat) := FrontierSearch.empty FrontierBitset.blocked deadline 3 16 (x::reversed)

private def group0 : List Nat := [3818, 3869]
private theorem ok0 : group0.all childDies=true := by decide +kernel

private def group1 : List Nat := [3897, 3937]
private theorem ok1 : group1.all childDies=true := by decide +kernel

private def group2 : List Nat := [3966, 3967]
private theorem ok2 : group2.all childDies=true := by decide +kernel

private def group3 : List Nat := [3969, 4022]
private theorem ok3 : group3.all childDies=true := by decide +kernel

private def group4 : List Nat := [4059, 4068]
private theorem ok4 : group4.all childDies=true := by decide +kernel

private def group5 : List Nat := [4090, 4134]
private theorem ok5 : group5.all childDies=true := by decide +kernel

private def group6 : List Nat := [4168, 4170]
private theorem ok6 : group6.all childDies=true := by decide +kernel

private def group7 : List Nat := [4173, 4179]
private theorem ok7 : group7.all childDies=true := by decide +kernel

private def group8 : List Nat := [4208, 4220]
private theorem ok8 : group8.all childDies=true := by decide +kernel

private def group9 : List Nat := [4224, 4225]
private theorem ok9 : group9.all childDies=true := by decide +kernel

private def group10 : List Nat := [4248, 4249]
private theorem ok10 : group10.all childDies=true := by decide +kernel

private def group11 : List Nat := [4260, 4263]
private theorem ok11 : group11.all childDies=true := by decide +kernel

private def group12 : List Nat := [4265, 4266]
private theorem ok12 : group12.all childDies=true := by decide +kernel

private def group13 : List Nat := [4274, 4275]
private theorem ok13 : group13.all childDies=true := by decide +kernel

private def group14 : List Nat := [4282, 4286]
private theorem ok14 : group14.all childDies=true := by decide +kernel

private def group15 : List Nat := [4291, 4292]
private theorem ok15 : group15.all childDies=true := by decide +kernel

private def group16 : List Nat := [4298, 4322]
private theorem ok16 : group16.all childDies=true := by decide +kernel

private def group17 : List Nat := [4324, 4330]
private theorem ok17 : group17.all childDies=true := by decide +kernel

private def group18 : List Nat := [4331, 4344]
private theorem ok18 : group18.all childDies=true := by decide +kernel

private def group19 : List Nat := [4362, 4368]
private theorem ok19 : group19.all childDies=true := by decide +kernel

private def group20 : List Nat := [4370, 4372]
private theorem ok20 : group20.all childDies=true := by decide +kernel

private def group21 : List Nat := [4373, 4377]
private theorem ok21 : group21.all childDies=true := by decide +kernel

private def group22 : List Nat := [4381, 4391]
private theorem ok22 : group22.all childDies=true := by decide +kernel

private def group23 : List Nat := [4394, 4396]
private theorem ok23 : group23.all childDies=true := by decide +kernel

private def group24 : List Nat := [4400, 4414]
private theorem ok24 : group24.all childDies=true := by decide +kernel

private def group25 : List Nat := [4420, 4423]
private theorem ok25 : group25.all childDies=true := by decide +kernel

private def group26 : List Nat := [4426, 4432]
private theorem ok26 : group26.all childDies=true := by decide +kernel

private def group27 : List Nat := [4442, 4453]
private theorem ok27 : group27.all childDies=true := by decide +kernel

private def group28 : List Nat := [4458, 4460]
private theorem ok28 : group28.all childDies=true := by decide +kernel

private def group29 : List Nat := [4461, 4462]
private theorem ok29 : group29.all childDies=true := by decide +kernel

private def group30 : List Nat := [4464, 4470]
private theorem ok30 : group30.all childDies=true := by decide +kernel

private def group31 : List Nat := [4479]
private theorem ok31 : group31.all childDies=true := by decide +kernel

private def kids : List Nat := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28 ++ group29 ++ group30 ++ group31
private theorem covers : FrontierSearch.allBits (fun x => kids.contains x) ((deadline 16).log2+1) 0 (FrontierSearch.available FrontierBitset.blocked (deadline 16) reversed)=true := by decide +kernel
private theorem join {a b : List Nat} (ha : a.all childDies=true) (hb : b.all childDies=true) :
    (a++b).all childDies=true := by simp only [List.all_append,ha,hb,Bool.and_self]

private theorem dead : kids.all childDies=true :=
  (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join ok0 ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27) ok28) ok29) ok30) ok31)

theorem sharp_19 : attains [4068, 4815, 6379, 7339] 4 6379 5832 18 ∧ lower 4 6379 5832 := by
  constructor
  · exact ⟨by decide, by decide, SortedTripleMask.b3_of_pass _ (by decide +kernel),
      by decide, by decide, by decide, by decide⟩
  · apply lower_of_empty _ _ _ (by decide)
    change FrontierSearch.allBits childDies ((deadline 16).log2+1) 0
      (FrontierSearch.available FrontierBitset.blocked (deadline 16) reversed)=true
    apply allBits_mono (p:=fun x => kids.contains x) _ _ _ _ covers
    intro i hi
    exact List.all_eq_true.mp dead i (by simpa using hi)

end Erdos41.Optimal15Rooted.Shard19
#print axioms Erdos41.Optimal15Rooted.Shard19.sharp_19
