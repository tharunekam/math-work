import MixedBlockCut

namespace Erdos142Interval90.MixedBlockCut
open Erdos142Interval90.OpposedDifferences

inductive GeometryTree where
  | leaf (near far : Block)
  | branch (site : Nat) (absent present : GeometryTree)

def GeometryTree.valid : GeometryTree → List Nat → List Nat → Bool
  | .leaf n f, seed, missing =>
    decide (n.slots++f.slots = (List.range 45).map (fun i => 45+i) ∧ n.limit+f.limit ≤ 19) &&
      (n.validWith seed missing && f.validWith seed missing)
  | .branch p no yes, seed, missing =>
    no.valid seed (p::missing) && yes.valid (p::seed) missing

theorem GeometryTree.sound {w : Nat} (free : ∀ a d, ¬Window w a d)
    (t : GeometryTree) (seed missing : List Nat) (inc : included w seed)
    (out : ∀ p ∈ missing, w.testBit p = false) (v : t.valid seed missing = true) :
    rightCount w ≤ 19 := by
  induction t generalizing seed missing with
  | leaf n f =>
    have both := Bool.and_eq_true_iff.mp v
    have bounds := Bool.and_eq_true_iff.mp both.2
    have layout : n.slots++f.slots = (List.range 45).map (fun i => 45+i) ∧
        n.limit+f.limit ≤ 19 := of_decide_eq_true both.1
    have a := block_bound_with free inc out n bounds.1
    have b := block_bound_with free inc out f bounds.2
    have size : rightCount w = n.slots.countP w.testBit + f.slots.countP w.testBit := by
      calc
        rightCount w = ((List.range 45).map (fun i => 45+i)).countP w.testBit := by
          simpa only [rightCount,List.countP_map]
        _ = _ := by rw [←layout.1,List.countP_append]
    have ceiling := layout.2
    omega
  | branch p no yes ihNo ihYes =>
    have branches := Bool.and_eq_true_iff.mp v
    cases hp : w.testBit p with
    | false =>
      apply ihNo seed (p::missing) inc ?_ branches.1
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · simpa only [h] using hp
      · exact out x h
    | true =>
      apply ihYes (p::seed) missing ?_ out branches.2
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · simpa only [h] using hp
      · exact inc x h

#print axioms GeometryTree.sound
end Erdos142Interval90.MixedBlockCut
