module
prelude
public import RootedDepth22Part0
public import RootedDepth22Part1
public import RootedDepth22Part2
public import RootedDepth22Part3
public import RootedDepth22Part4
public import RootedDepth22Part5
public import RootedDepth22Part6
public import RootedDepth22Part7
public import RootedDepth22Part8
public import RootedDepth22Part9
public import RootedDepth22Part10
public import RootedDepth22Part11
public import RootedDepth22Part12
public import RootedDepth22Part13
public import RootedDepth22Part14
public import RootedDepth22Part15
public import RootedDepth22Part16
public import RootedDepth22Part17
public import RootedDepth22Part18
public import RootedDepth22Part19
public import RootedDepth22Part20
public import RootedDepth22Part21
public import RootedDepth22Part22
public import RootedDepth22Part23
public import RootedDepth22Part24
public import RootedDepth22Part25
public import RootedCubicBridge
public import Rooted20To22Upper

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private def keys : List Nat := keys0++keys1++keys2++keys3++keys4++keys5++keys6++keys7++keys8++keys9++keys10++keys11++keys12++keys13++keys14++keys15++keys16++keys17++keys18++keys19++keys20++keys21++keys22++keys23++keys24++keys25

private theorem coverage : FrontierSearch.allBits (fun x => (FrontierExactBitset.twiceMask reversedPrefix).testBit (2*x) || keys.contains x)
    ((deadline 15).log2+1) 0 (FrontierSearch.available FrontierBitset.blocked (deadline 15) reversedPrefix)=true :=
  by decide +kernel

private theorem combined : keys.all childDies=true := by
  simp only [keys,List.all_append,holds0,holds1,holds2,holds3,holds4,holds5,holds6,holds7,holds8,holds9,holds10,holds11,holds12,holds13,holds14,holds15,holds16,holds17,holds18,holds19,holds20,holds21,holds22,holds23,holds24,holds25,Bool.and_self]

private theorem empty : FrontierCandidates.empty deadline 8 14 reversedPrefix=true :=
  FrontierCandidates.children_empty deadline 7 14 reversedPrefix keys coverage combined

theorem strict_refuted {P : Nat → Prop} (hP : PrefixTransplant.B3 P) (xs : List Nat)
    (hp : PrefixTransplant.Supported P reversedPrefix) (hx : PrefixTransplant.Supported P xs)
    (hl : xs.length=8) (hf : RootedFrontier.Follows deadline 14 reversedPrefix xs) : False :=
  FrontierCandidates.refutes hP
    deadline 8 14 reversedPrefix xs empty hp hx hl hf

theorem sharp :
    Rooted20To22Upper.Attains Rooted20To22Upper.row22 22 12861 10648 22 ∧
    ∀ xs : List Nat, xs.length=8 →
      (Rooted20To22Upper.fixedPrefix++xs).Pairwise (· < ·) →
      PrefixTransplant.B3 (fun x => x∈Rooted20To22Upper.fixedPrefix++xs) →
      ∃ i : Fin 8, 12861*(14+i.val+1)^3 ≤ 10648*(xs[i.val]?.getD 0) := by
  refine ⟨Rooted20To22Upper.attained_22,?_⟩
  intro xs hl hi hb
  have pref : reversedPrefix.reverse=Rooted20To22Upper.fixedPrefix := by decide
  apply RootedCubicBridge.exists_large (q:=10648) (p:=12861) (depth:=14)
    (by decide) reversedPrefix xs _ hl (by simpa [pref] using hi) (by simpa [pref] using hb)
  intro P hP hr hx hf
  exact strict_refuted hP xs hr hx hl hf

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.strict_refuted
#print axioms Erdos41.RootedDepth22Lower.sharp
