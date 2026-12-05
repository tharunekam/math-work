module
prelude

public import SumsetCircuits
public import PrefixTransplant
public import ListTripleBridge
public import FormalConjectures.ErdosProblems.«41»

@[expose] public section
namespace Erdos41

/-- The canonical list projection preserves the exact three-term data used upstream. -/
theorem list_B3_iff_upstream (P : ℕ → Prop) :
    PrefixTransplant.B3 P ↔ NtupleCondition {n : ℕ | P n} 3 :=
  ListTripleBridge.list_iff_multiset_quotient P

theorem rectangleFree_of_triple {A : Set ℕ} (hA : NtupleCondition A 3) :
    SumsetCircuits.RectangleFree (fun z => z ∈ A) :=
  ListTripleBridge.rectangle ((list_B3_iff_upstream (· ∈ A)).mpr hA)

theorem circuit_bound_of_upstream {n : ℕ} (C : SumsetCircuits.Circuit n) (out : Fin n)
    (hA : NtupleCondition {z : ℕ | z ∈ C.val out} 3) :
    (C.val out).length ≤ C.joinGates.length + 1 :=
  SumsetCircuits.union_gate_bound C out (rectangleFree_of_triple hA)

#print axioms circuit_bound_of_upstream
#print axioms list_B3_iff_upstream
end Erdos41
