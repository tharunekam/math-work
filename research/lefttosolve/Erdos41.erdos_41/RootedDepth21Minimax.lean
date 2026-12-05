module
prelude
public import RootedDepth21Part0
public import RootedDepth21Part1
public import RootedDepth21Part2
public import RootedDepth21Part3
public import RootedDepth21Part4
public import RootedDepth21Part5
public import RootedCubicBridge
public import Rooted20To22Upper

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private def keys : List Nat := keys0++keys1++keys2++keys3++keys4++keys5

private theorem coverage : FrontierSearch.allBits (fun x => keys.contains x)
    ((deadline 15).log2+1) 0 (FrontierSearch.available block (deadline 15) reversedPrefix)=true :=
  by decide +kernel

private theorem combined : keys.all childDies=true := by
  simp only [keys,List.all_append,holds0,holds1,holds2,holds3,holds4,holds5,Bool.and_self]

private theorem empty : FrontierSearch.empty block deadline 7 14 reversedPrefix=true :=
  FrontierSplitting.children_empty block deadline 6 14 reversedPrefix keys coverage combined

theorem strict_refuted {P : Nat → Prop} (hP : PrefixTransplant.B3 P) (xs : List Nat)
    (hp : PrefixTransplant.Supported P reversedPrefix) (hx : PrefixTransplant.Supported P xs)
    (hl : xs.length=7) (hf : RootedFrontier.Follows deadline 14 reversedPrefix xs) : False :=
  FrontierSearch.refutes block (FrontierExactBitset.sparse_excludes [6055,6080,10357,3781,3944,4178] hP)
    deadline 7 14 reversedPrefix xs empty hp hx hl hf

theorem sharp :
    Rooted20To22Upper.Attains Rooted20To22Upper.row21 21 10704 9261 21 ∧
    ∀ xs : List Nat, xs.length=7 →
      (Rooted20To22Upper.fixedPrefix++xs).Pairwise (· < ·) →
      PrefixTransplant.B3 (fun x => x∈Rooted20To22Upper.fixedPrefix++xs) →
      ∃ i : Fin 7, 10704*(14+i.val+1)^3 ≤ 9261*(xs[i.val]?.getD 0) := by
  refine ⟨Rooted20To22Upper.attained_21,?_⟩
  intro xs hl hi hb
  have pref : reversedPrefix.reverse=Rooted20To22Upper.fixedPrefix := by decide
  apply RootedCubicBridge.exists_large (q:=9261) (p:=10704) (depth:=14)
    (by decide) reversedPrefix xs _ hl (by simpa [pref] using hi) (by simpa [pref] using hb)
  intro P hP hr hx hf
  exact strict_refuted hP xs hr hx hl hf

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.strict_refuted
#print axioms Erdos41.RootedDepth21Lower.sharp
