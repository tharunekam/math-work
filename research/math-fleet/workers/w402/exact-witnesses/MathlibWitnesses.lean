import SmallWitnesses
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos64.SmallWitness

open SimpleGraph

/-- Realize the reflected, loopless symmetric adjacency list on its exact vertex set. -/
def graphOfList (adjacent : Nat → List Nat) (order : Nat) (valid : validGraph adjacent order = true) :
    SimpleGraph (Fin order) where
  Adj u v := v.val ∈ adjacent u.val
  symm := ⟨fun u v edge => ((validGraph_sound adjacent order valid u.val u.isLt).2.2 v.val edge).2⟩
  loopless := ⟨fun u => (validGraph_sound adjacent order valid u.val u.isLt).2.1⟩

instance graphOfListDecidable (adjacent : Nat → List Nat) (order : Nat) (valid : validGraph adjacent order = true) :
    DecidableRel (graphOfList adjacent order valid).Adj :=
  fun u v => inferInstanceAs (Decidable (v.val ∈ adjacent u.val))

theorem degree_graphOfList (adjacent : Nat → List Nat) (order : Nat)
    (valid : validGraph adjacent order = true) (u : Fin order) :
    (graphOfList adjacent order valid).degree u = (adjacent u.val).length := by
  let H := graphOfList adjacent order valid
  let value : Fin order ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  have mapped : (H.neighborFinset u).map value = (adjacent u.val).toFinset := by
    ext w
    simp only [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨v, present, rfl⟩
      exact (H.mem_neighborFinset u v).mp present
    · intro edge
      let v : Fin order := ⟨w, ((validGraph_sound adjacent order valid u.val u.isLt).2.2 w edge).1⟩
      exact ⟨v, (H.mem_neighborFinset u v).mpr edge, rfl⟩
  calc
    _ = (H.neighborFinset u).card := rfl
    _ = ((H.neighborFinset u).map value).card := (Finset.card_map _).symm
    _ = (adjacent u.val).toFinset.card := congrArg Finset.card mapped
    _ = _ := List.toFinset_card_of_nodup (validGraph_sound adjacent order valid u.val u.isLt).1

theorem route_of_copy4 (adjacent : Nat → List Nat) (order : Nat) (valid : validGraph adjacent order = true)
    (contained : cycleGraph 4 ⊑ graphOfList adjacent order valid) : HasSimpleCycle adjacent order 4 := by
  obtain ⟨f⟩ := contained
  have distinct (i j : Fin 4) (different : i ≠ j) : (f i).val ≠ (f j).val :=
    fun eq => different (f.injective (Fin.ext eq))
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) : (f j).val ∈ adjacent (f i).val :=
    f.toHom.map_adj h
  refine ⟨(f 0).val, (f 0).isLt, [(f 1).val,(f 2).val,(f 3).val], rfl, ?_⟩
  simp only [Route, List.mem_cons, List.not_mem_nil, or_false, not_or]
  repeat' apply And.intro
  all_goals first | exact edge _ _ (by decide) | exact distinct _ _ (by decide)

theorem route_of_copy8 (adjacent : Nat → List Nat) (order : Nat) (valid : validGraph adjacent order = true)
    (contained : cycleGraph 8 ⊑ graphOfList adjacent order valid) : HasSimpleCycle adjacent order 8 := by
  obtain ⟨f⟩ := contained
  have distinct (i j : Fin 8) (different : i ≠ j) : (f i).val ≠ (f j).val :=
    fun eq => different (f.injective (Fin.ext eq))
  have edge (i j : Fin 8) (h : (cycleGraph 8).Adj i j) : (f j).val ∈ adjacent (f i).val :=
    f.toHom.map_adj h
  refine ⟨(f 0).val, (f 0).isLt, [(f 1).val,(f 2).val,(f 3).val,(f 4).val,(f 5).val,(f 6).val,(f 7).val], rfl, ?_⟩
  simp only [Route, List.mem_cons, List.not_mem_nil, or_false, not_or]
  repeat' apply And.intro
  all_goals first | exact edge _ _ (by decide) | exact distinct _ _ (by decide)

private theorem valid19 : validGraph neighbors19 19 = true := by decide +kernel

def witness19 : SimpleGraph (Fin 19) := graphOfList neighbors19 19 valid19

instance : DecidableRel witness19.Adj := graphOfListDecidable _ _ valid19

private def ring19 : Fin 16 → Fin 19 := ![0,1,4,9,10,16,15,17,18,13,11,5,2,6,8,3]

theorem witness19_sharp :
    (∀ v : Fin 19, 2 ≤ witness19.degree v ∧ (witness19.degree v = 2 ↔ v.val = 1 ∨ v.val = 12)) ∧
    ¬(cycleGraph 4 ⊑ witness19) ∧ ¬(cycleGraph 8 ⊑ witness19) ∧ cycleGraph 16 ⊑ witness19 := by
  refine ⟨?_, fun copy => graph19_no_four_or_eight.1 (route_of_copy4 _ _ valid19 copy),
    fun copy => graph19_no_four_or_eight.2 (route_of_copy8 _ _ valid19 copy), ?_⟩
  · intro v
    simpa only [witness19, degree_graphOfList] using graph19_degree v
  · have injective : ∀ i j : Fin 16, ring19 i = ring19 j → i = j := by decide +kernel
    have sends : ∀ i j : Fin 16, (cycleGraph 16).Adj i j → witness19.Adj (ring19 i) (ring19 j) := by
      decide +kernel
    exact ⟨⟨⟨ring19, fun {i j} => sends i j⟩, fun {i j} => injective i j⟩⟩

private theorem valid20 : validGraph neighbors20 20 = true := by decide +kernel

def witness20 : SimpleGraph (Fin 20) := graphOfList neighbors20 20 valid20

instance : DecidableRel witness20.Adj := graphOfListDecidable _ _ valid20

private def ring20 : Fin 16 → Fin 20 := ![0,1,4,9,13,11,10,12,15,18,16,7,6,14,8,3]

theorem witness20_sharp :
    (∀ v : Fin 20, 2 ≤ witness20.degree v ∧ (witness20.degree v = 2 ↔ v.val = 1 ∨ v.val = 5)) ∧
    ¬(cycleGraph 4 ⊑ witness20) ∧ ¬(cycleGraph 8 ⊑ witness20) ∧ cycleGraph 16 ⊑ witness20 := by
  refine ⟨?_, fun copy => graph20_no_four_or_eight.1 (route_of_copy4 _ _ valid20 copy),
    fun copy => graph20_no_four_or_eight.2 (route_of_copy8 _ _ valid20 copy), ?_⟩
  · intro v
    simpa only [witness20, degree_graphOfList] using graph20_degree v
  · have injective : ∀ i j : Fin 16, ring20 i = ring20 j → i = j := by decide +kernel
    have sends : ∀ i j : Fin 16, (cycleGraph 16).Adj i j → witness20.Adj (ring20 i) (ring20 j) := by
      decide +kernel
    exact ⟨⟨⟨ring20, fun {i j} => sends i j⟩, fun {i j} => injective i j⟩⟩

private theorem valid21 : validGraph neighbors21 21 = true := by decide +kernel

def witness21 : SimpleGraph (Fin 21) := graphOfList neighbors21 21 valid21

instance : DecidableRel witness21.Adj := graphOfListDecidable _ _ valid21

private def ring21 : Fin 16 → Fin 21 := ![0,1,4,9,16,14,15,17,19,20,10,11,2,6,7,3]

theorem witness21_sharp :
    (∀ v : Fin 21, 2 ≤ witness21.degree v ∧ (witness21.degree v = 2 ↔ v.val = 1 ∨ v.val = 5)) ∧
    ¬(cycleGraph 4 ⊑ witness21) ∧ ¬(cycleGraph 8 ⊑ witness21) ∧ cycleGraph 16 ⊑ witness21 := by
  refine ⟨?_, fun copy => graph21_no_four_or_eight.1 (route_of_copy4 _ _ valid21 copy),
    fun copy => graph21_no_four_or_eight.2 (route_of_copy8 _ _ valid21 copy), ?_⟩
  · intro v
    simpa only [witness21, degree_graphOfList] using graph21_degree v
  · have injective : ∀ i j : Fin 16, ring21 i = ring21 j → i = j := by decide +kernel
    have sends : ∀ i j : Fin 16, (cycleGraph 16).Adj i j → witness21.Adj (ring21 i) (ring21 j) := by
      decide +kernel
    exact ⟨⟨⟨ring21, fun {i j} => sends i j⟩, fun {i j} => injective i j⟩⟩

end Erdos64.SmallWitness

#print axioms Erdos64.SmallWitness.witness19_sharp
#print axioms Erdos64.SmallWitness.witness20_sharp
#print axioms Erdos64.SmallWitness.witness21_sharp
