import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace W868.GraphCounter

open SimpleGraph

/-- A duplicate-free list carries one Boolean per numerical variable. An
injective decoding and coverage of the selected set identify the popcount
without any dependence on an ordering formula for the variable IDs. -/
theorem count_eq_card {X : Type*} (raw : List Nat) (base : Nat → Bool)
    (selected : Set X) (decode : Nat → X) (unique : raw.Nodup)
    (inject : ∀ i ∈ raw, ∀ j ∈ raw, decode i = decode j → i = j)
    (covers : ∀ y ∈ selected, ∃ i ∈ raw, decode i = y)
    (truth : ∀ i ∈ raw, base i = true ↔ decode i ∈ selected) :
    raw.countP base = Nat.card selected := by
  classical
  let active := (raw.filter base).toFinset
  have mem (i : Nat) : i ∈ active ↔ i ∈ raw ∧ base i = true := by simp [active]
  let f (i : active) : selected := ⟨decode i, (truth i ((mem i).mp i.property).1).mp
    ((mem i).mp i.property).2⟩
  have fi : Function.Injective f := by
    intro a b equal
    exact Subtype.ext (inject a ((mem a).mp a.property).1 b ((mem b).mp b.property).1
      (congrArg Subtype.val equal))
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨i,hi,e⟩ := covers y y.property
    have on : base i = true := (truth i hi).mpr (e.symm ▸ y.property)
    exact ⟨⟨i,(mem i).mpr ⟨hi,on⟩⟩,Subtype.ext e⟩
  calc
    raw.countP base = (raw.filter base).length := List.countP_eq_length_filter
    _ = active.card := (List.toFinset_card_of_nodup (unique.filter _)).symm
    _ = Nat.card active := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card selected := Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)

/-- Count the graph's actual edges through any duplicate-free list of variable
IDs that enumerates all unordered pairs of distinct vertices injectively. -/
theorem edge_count {V : Type*} (G : SimpleGraph V) (raw : List Nat) (base : Nat → Bool)
    (pair : Nat → Sym2 V) (unique : raw.Nodup)
    (inject : ∀ i ∈ raw, ∀ j ∈ raw, pair i = pair j → i = j)
    (covers : ∀ q : Sym2 V, ¬ q.IsDiag → ∃ i ∈ raw, pair i = q)
    (truth : ∀ i ∈ raw, base i = true ↔ pair i ∈ G.edgeSet) :
    raw.countP base = Nat.card G.edgeSet :=
  count_eq_card raw base G.edgeSet pair unique inject
    (fun q h => covers q (G.not_isDiag_of_mem_edgeSet h)) truth

/-- In an incident-edge list the variable represents the edge between the
chosen vertex and the decoded other endpoint. Its popcount is the degree. -/
theorem degree_count {V : Type*} (G : SimpleGraph V) (x : V) (raw : List Nat)
    (base : Nat → Bool) (other : Nat → V) (unique : raw.Nodup)
    (inject : ∀ i ∈ raw, ∀ j ∈ raw, other i = other j → i = j)
    (covers : ∀ y, x ≠ y → ∃ i ∈ raw, other i = y)
    (truth : ∀ i ∈ raw, base i = true ↔ G.Adj x (other i)) :
    raw.countP base = Nat.card (G.neighborSet x) :=
  count_eq_card raw base (G.neighborSet x) other unique inject
    (fun y h => covers y (G.ne_of_adj h)) truth

end W868.GraphCounter

#print axioms W868.GraphCounter.edge_count
#print axioms W868.GraphCounter.degree_count
