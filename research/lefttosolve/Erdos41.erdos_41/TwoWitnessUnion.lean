module
prelude
public import FiniteSupportCubicSearch

@[expose] public section
namespace Erdos41.TwoWitnessUnion
open FiniteSupportCubicSearch

set_option maxRecDepth 131072
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 65536

def pool : List Nat := [0,3,6,8,14,23,26,43,47,68,107,120,161,252,267,324,540,568,601,941,1071,1464,1556,1810,2027,2646,2723,3128,3333,3746,3767,4543,4860,5415,5586,6582,6610,7722,7826]
def first : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
def second : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]

theorem leaves : search 19 [0] pool=[first,second] := by decide +kernel

theorem classify {P : Nat → Prop} (hP : PrefixTransplant.B3 P) (s : List Nat)
    (len : s.length=19) (support : ∀x∈0::s,P x) (allowed : ∀x∈s,x∈pool)
    (order : (0::s).Pairwise (· < ·)) (price : Fits 1 s) :
    0::s=first ∨ 0::s=second := by
  obtain ⟨positive,tail⟩ := List.pairwise_cons.mp order
  have old : ∀x∈[0],P x := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact support 0 List.mem_cons_self
  have free : ∀x∈s,x∉[0] := by
    intro x hx h
    have e := List.mem_singleton.mp h
    have p := positive x hx
    omega
  have result := complete hP s [0] pool old (fun x hx => support x (List.mem_cons_of_mem 0 hx))
    free allowed tail price
  rw [len,leaves] at result
  simpa using result

private def Saturated (row : List Nat) : Prop :=
  (FrontierBitset.blocked row &&& (2^9262-1))=2^9262-1

private theorem first_closed : Saturated first := by
  unfold Saturated
  decide +kernel

private theorem second_closed : Saturated second := by
  unfold Saturated
  decide +kernel

/-- Only the first twenty sites must lie in the 39-site pool. The final
site may be any new integer within the full rank-21 cubic deadline. -/
theorem no_twenty_first {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (s : List Nat) (x : Nat) (len : s.length=19) (support : ∀y∈0::s,P y)
    (allowed : ∀y∈s,y∈pool) (order : (0::s).Pairwise (· < ·))
    (price : Fits 1 s) (fresh : x∉0::s) (deadline : x≤9261) : ¬P x := by
  have sat : Saturated (0::s) := by
    rcases classify hP s len support allowed order price with a|b
    · rw [a]; exact first_closed
    · rw [b]; exact second_closed
  have mask : (2^9262-1).testBit x=true := by simp (config := { decide := true }) [show x<9262 by omega]
  have flag := congrArg (fun v : Nat => v.testBit x) sat
  change ((FrontierBitset.blocked (0::s) &&& (2^9262-1)).testBit x)=(2^9262-1).testBit x at flag
  rw [Nat.testBit_and,mask] at flag
  exact FrontierBitset.blocked_excludes hP (0::s) support x fresh (by simpa using flag)

end Erdos41.TwoWitnessUnion
#print axioms Erdos41.TwoWitnessUnion.leaves
#print axioms Erdos41.TwoWitnessUnion.classify
#print axioms Erdos41.TwoWitnessUnion.no_twenty_first
