import SurvivorWords00000
import SurvivorWords01024
import SurvivorWords02048
import SurvivorWords03072
import SurvivorWords04096
import SurvivorWords05120
import SurvivorWords06144
import SurvivorWords07168
import SurvivorWords08192
import SurvivorWords09216
import SurvivorWords10240
import SurvivorWords11264
import SurvivorWords12288
import SurvivorWords13312
import SurvivorWords14336
import SurvivorWords15360
import SurvivorWords16384
import SurvivorWords17408
import SurvivorWords18432
import SurvivorWords19456
import SurvivorWords20480
import SurvivorWords21504
import SurvivorWords22528
import SurvivorWords23552
import SurvivorWords24576
import SurvivorWords25600
import SurvivorWords26624
import SurvivorWords27648
import SurvivorWords28672
import SurvivorWords29696
import SurvivorWords30720
import SurvivorWords31744
import SurvivorWords32768
import SurvivorWords33792

namespace Erdos142Interval90.WholeRight

def survivorChunks : List (Array Nat) := [chunk00000,chunk01024,chunk02048,chunk03072,chunk04096,chunk05120,chunk06144,chunk07168,chunk08192,chunk09216,chunk10240,chunk11264,chunk12288,chunk13312,chunk14336,chunk15360,chunk16384,chunk17408,chunk18432,chunk19456,chunk20480,chunk21504,chunk22528,chunk23552,chunk24576,chunk25600,chunk26624,chunk27648,chunk28672,chunk29696,chunk30720,chunk31744,chunk32768,chunk33792]

def survivorWords : List Nat := survivorChunks.flatMap Array.toList

def wordAt (i : Nat) : Option Nat := do
  let chunk ← survivorChunks[i/1024]?
  chunk[i%1024]?

theorem wordAt_mem {i w : Nat} (hit : wordAt i = some w) : w ∈ survivorWords := by
  cases h : survivorChunks[i/1024]? with
  | none => simp [wordAt,h] at hit
  | some c =>
    have inChunk : c[i%1024]? = some w := by simpa [wordAt,h] using hit
    exact List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? h,
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? inChunk)⟩

private def locate (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 33840
  | fuel+1, lo, hi => if lo ≥ hi then 33840 else
    let mid := (lo+hi)/2
    match wordAt mid with
    | none => 33840
    | some x => if w=x then mid else if w<x then locate w fuel lo mid else locate w fuel (mid+1) hi

def survivorMember (w : Nat) : Bool := decide (wordAt (locate w 17 0 33840) = some w)

theorem survivorMember_mem {w : Nat} (found : survivorMember w = true) : w ∈ survivorWords :=
  wordAt_mem (of_decide_eq_true found)

#print axioms survivorMember_mem
end Erdos142Interval90.WholeRight
