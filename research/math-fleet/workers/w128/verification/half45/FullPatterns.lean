import ShardedCover
import Extrema

namespace FourTermInterval.Half24

open AffineCover Extrema

private def on (m : Nat) := (List.range 45).filter (m.testBit ·)
private def off (m : Nat) := (List.range 45).filter (fun i => !m.testBit i)

private theorem apply_mask {m upper : Nat} {s : Nat → Bool}
    (verified : ConditionalBranch verifiedBank 90 upper (on m) (off m))
    (h : Free s 90) (same : mask s 0 45 = m) : count s 0 90 ≤ upper := by
  have eq (i : Nat) (hi : i < 45) : m.testBit i = s i := by
    rw [← same]
    simpa using mask_testBit s 0 45 i hi
  apply verified verifiedBank_sound s h
  · intro i hi
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hi
    exact (eq i (List.mem_range.mp hr)).symm.trans hb
  · intro i hi
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hi
    rw [← eq i (List.mem_range.mp hr)]
    simpa using hb

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def tree0 : Certificate := .dual 24 [⟨42,1,4,3,24⟩, ⟨74,1,4,3,1⟩, ⟨34,4,4,3,24⟩, ⟨35,4,4,3,24⟩, ⟨18,10,4,3,24⟩, ⟨77,4,4,3,1⟩, ⟨34,5,4,3,14⟩, ⟨67,5,4,3,8⟩, ⟨70,5,4,3,8⟩, ⟨32,6,4,3,24⟩, ⟨63,6,4,3,1⟩, ⟨70,6,4,3,2⟩, ⟨9,14,4,3,24⟩, ⟨63,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨22,10,4,3,24⟩, ⟨58,9,4,3,2⟩, ⟨24,10,4,3,14⟩, ⟨7,16,4,3,24⟩, ⟨5,17,4,3,24⟩, ⟨0,19,4,3,24⟩, ⟨39,14,4,3,1⟩, ⟨23,15,4,3,10⟩, ⟨28,15,4,3,11⟩, ⟨28,16,4,3,6⟩, ⟨4,19,4,3,24⟩, ⟨5,19,4,3,24⟩, ⟨17,18,4,3,11⟩, ⟨15,19,4,3,2⟩, ⟨4,20,4,3,14⟩, ⟨18,20,4,3,11⟩, ⟨19,20,4,3,1⟩, ⟨23,20,4,3,11⟩, ⟨2,21,4,3,24⟩, ⟨17,21,4,3,3⟩, ⟨18,21,4,3,8⟩, ⟨0,22,4,3,11⟩, ⟨15,24,4,3,11⟩, ⟨5,27,4,3,10⟩, ⟨4,28,4,3,10⟩, ⟨4,5,18,11,10⟩, ⟨66,1,24,14,13⟩]

theorem fullPattern0 {s : Nat → Bool} (h : Free s 90)
    (hmask : mask s 0 45 = 31804531573431) : count s 0 90 ≤ 40 :=
  apply_mask (branch_leaf tree0 (by decide +kernel)) h hmask

#print axioms fullPattern0

private def tree1 : Certificate := .dual 1 [⟨42,1,4,3,1⟩, ⟨40,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨9,13,4,3,1⟩, ⟨7,14,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨27,8,4,3,1⟩, ⟨7,15,4,3,1⟩, ⟨26,9,4,3,1⟩, ⟨12,14,4,3,1⟩, ⟨16,13,4,3,1⟩, ⟨5,17,4,3,1⟩, ⟨12,15,4,3,1⟩, ⟨10,16,4,3,1⟩, ⟨2,19,4,3,1⟩, ⟨9,17,4,3,1⟩, ⟨10,17,4,3,1⟩, ⟨2,20,4,3,1⟩, ⟨6,19,4,3,1⟩, ⟨1,21,4,3,1⟩, ⟨2,21,4,3,1⟩, ⟨66,1,24,14,1⟩]

theorem fullPattern1 {s : Nat → Bool} (h : Free s 90)
    (hmask : mask s 0 45 = 32608170874599) : count s 0 90 ≤ 39 :=
  apply_mask (branch_leaf tree1 (by decide +kernel)) h hmask

#print axioms fullPattern1

end FourTermInterval.Half24
