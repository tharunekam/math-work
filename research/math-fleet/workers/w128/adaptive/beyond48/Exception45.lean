import ShardedCover

namespace FourTermInterval.AffineCover.Exception45
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def prefix0 : List Nat := [2,4,5,7,9,17,18,19,22,23,24,28,32,34,35,37,38,39,42,43,44]
private def dual0 : Certificate := .dual 24 [⟨42,1,4,3,24⟩, ⟨74,1,4,3,1⟩, ⟨34,4,4,3,24⟩, ⟨35,4,4,3,24⟩, ⟨18,10,4,3,24⟩, ⟨77,4,4,3,1⟩, ⟨34,5,4,3,14⟩, ⟨67,5,4,3,8⟩, ⟨70,5,4,3,8⟩, ⟨32,6,4,3,24⟩, ⟨63,6,4,3,1⟩, ⟨70,6,4,3,2⟩, ⟨9,14,4,3,24⟩, ⟨63,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨22,10,4,3,24⟩, ⟨58,9,4,3,2⟩, ⟨24,10,4,3,14⟩, ⟨7,16,4,3,24⟩, ⟨5,17,4,3,24⟩, ⟨0,19,4,3,24⟩, ⟨39,14,4,3,1⟩, ⟨23,15,4,3,10⟩, ⟨28,15,4,3,11⟩, ⟨28,16,4,3,6⟩, ⟨4,19,4,3,24⟩, ⟨5,19,4,3,24⟩, ⟨17,18,4,3,11⟩, ⟨15,19,4,3,2⟩, ⟨4,20,4,3,14⟩, ⟨18,20,4,3,11⟩, ⟨19,20,4,3,1⟩, ⟨23,20,4,3,11⟩, ⟨2,21,4,3,24⟩, ⟨17,21,4,3,3⟩, ⟨18,21,4,3,8⟩, ⟨0,22,4,3,11⟩, ⟨15,24,4,3,11⟩, ⟨5,27,4,3,10⟩, ⟨4,28,4,3,10⟩, ⟨4,5,18,11,10⟩, ⟨66,1,24,14,13⟩, ⟨0,1,24,14,24⟩, ⟨24,1,18,11,24⟩]
theorem ifPrefix0 {s : Nat → Bool} (free : Free s 90)
    (chosen : ∀ i ∈ prefix0, s i = true) : count s 0 90 ≤ 46 := by
  have result : ConditionalBranch verifiedBank 90 46 prefix0 [] :=
    branch_leaf dual0 (by decide +kernel)
  exact result verifiedBank_sound s free chosen (by simp)
#print axioms ifPrefix0

def prefix1 : List Nat := [2,6,7,9,10,12,16,20,21,22,25,26,27,29,35,37,39,40,42,43,44]
private def dual1 : Certificate := .dual 1 [⟨42,1,4,3,1⟩, ⟨40,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨9,13,4,3,1⟩, ⟨7,14,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨27,8,4,3,1⟩, ⟨7,15,4,3,1⟩, ⟨26,9,4,3,1⟩, ⟨12,14,4,3,1⟩, ⟨16,13,4,3,1⟩, ⟨5,17,4,3,1⟩, ⟨12,15,4,3,1⟩, ⟨10,16,4,3,1⟩, ⟨2,19,4,3,1⟩, ⟨9,17,4,3,1⟩, ⟨10,17,4,3,1⟩, ⟨2,20,4,3,1⟩, ⟨6,19,4,3,1⟩, ⟨1,21,4,3,1⟩, ⟨2,21,4,3,1⟩, ⟨66,1,24,14,1⟩, ⟨0,1,24,14,1⟩, ⟨24,1,18,11,1⟩]
theorem ifPrefix1 {s : Nat → Bool} (free : Free s 90)
    (chosen : ∀ i ∈ prefix1, s i = true) : count s 0 90 ≤ 46 := by
  have result : ConditionalBranch verifiedBank 90 46 prefix1 [] :=
    branch_leaf dual1 (by decide +kernel)
  exact result verifiedBank_sound s free chosen (by simp)
#print axioms ifPrefix1

end FourTermInterval.AffineCover.Exception45
