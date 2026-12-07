import W868Draft.WeightedRegistryGraph
import W868Draft.TenStructure
import W868Draft.CriticalSupportBound

namespace W868.CriticalBlocks

open W868.SatProfiles SimpleGraph

/-- Hypotheses supplied to the individual graph-certificate adapters. Each
adapter can discard the hypotheses unused by its own verified clauses. -/
def ProfileAllowsFour (n : Nat) (p : Profile) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → Nat.card G.edgeSet ≤ 28 →
    (∀ x, minimumDegree p ≤ Nat.card (G.neighborSet x)) →
    (∀ (x y : Fin n) b, prescribed p x y=some b → (G.Adj x y ↔ b=true)) →
    (∀ i j : Fin n, i<j → (profileWord p)[i.val]? = (profileWord p)[j.val]? →
      ∀ k : Fin n, k≠i → k≠j →
        (∀ t < k, t≠i → t≠j → (G.Adj i t ↔ G.Adj j t)) → G.Adj j k → G.Adj i k) →
    G.Colorable 4

private def forcedCount (n : Nat) (p : Profile) : Nat :=
  (Finset.univ.filter fun x : Fin n => prescribed p 0 x = some true).card

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem forced_count_lower {n : Nat} (order : n=11 ∨ n=12 ∨ n=13)
    {p : Profile} (listed : p ∈ registry n) : minimumDegree p ≤ forcedCount n p := by
  have ok : (registry n).all (fun q => decide (minimumDegree q ≤ forcedCount n q))=true := by
    rcases order with rfl|rfl|rfl <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp ok p listed)

/-- Every prescribed positive centre entry contributes a distinct edge. -/
theorem numbered_center_lower_bound {n : Nat} [NeZero n] (order : n=11 ∨ n=12 ∨ n=13)
    (G : SimpleGraph (Fin n)) (p : Profile) (listed : p ∈ registry n)
    (mask : ∀ (x y : Fin n) b, prescribed p x y=some b → (G.Adj x y ↔ b=true)) :
    minimumDegree p ≤ Nat.card (G.neighborSet 0) := by
  classical
  have incl : (Finset.univ.filter fun x : Fin n => prescribed p 0 x = some true) ⊆ G.neighborFinset 0 := by
    intro x hx
    exact (G.mem_neighborFinset _ _).mpr ((mask 0 x true (Finset.mem_filter.mp hx).2).mpr rfl)
  have count := (forced_count_lower order listed).trans (Finset.card_le_card incl)
  simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree,G.card_neighborFinset_eq_degree] using count

/-- Three order-ten partial masks and fifteen structured cases imply the
finite 28-edge theorem. The structural and computational assumptions are
exposed at their public semantic types. -/
theorem four_colour_from_final_registry
    (small₁ : AllowsFour (1,2,2,4)) (small₂ : AllowsFour (1,2,3,3))
    (small₃ : AllowsFour (2,2,2,3))
    (cases : ∀ n, n=11 ∨ n=12 ∨ n=13 → ∀ p ∈ finalRegistry n, ProfileAllowsFour n p)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (free : G.CliqueFree 4)
    (edges : Nat.card G.edgeSet ≤ 28) : G.Colorable 4 := by
  classical
  by_contra bad
  obtain ⟨S,noK,cap,size,hard,deletions,v,minimum,cost⟩ := exists_critical_support_le_thirteen G free edges bad
  let H := G.induce (S : Set V)
  by_cases little : Fintype.card S ≤ 10
  · exact hard (ten_of_three_templates small₁ small₂ small₃ H little noK)
  have order : Fintype.card S=11 ∨ Fintype.card S=12 ∨ Fintype.card S=13 := by omega
  obtain ⟨c,off,seen,_⟩ := deletions v
  have cost' : Fintype.card S * Nat.card (H.neighborSet v) ≤ 56 := by
    simpa only [Nat.mul_comm] using cost
  obtain ⟨p,f,listed,center,fixed,canonical⟩ :=
    canonical_final_numbering H v c off seen order cost' minimum noK cap hard
  let : NeZero (Fintype.card S) := ⟨by omega⟩
  let K := H.comap f
  let eqv : K ≃g H := SimpleGraph.Iso.comap f H
  have freeK : K.CliqueFree 4 := SimpleGraph.CliqueFree.comap eqv.toCopy.isContained noK
  have capK : Nat.card K.edgeSet ≤ 28 := (Nat.card_congr eqv.mapEdgeSet).le.trans cap
  have raw : p ∈ registry (Fintype.card S) := (List.mem_filter.mp (List.mem_filter.mp listed).1).1
  have degree0 := numbered_center_lower_bound order K p raw fixed
  have entry (x : Fin (Fintype.card S)) : Nat.card (K.neighborSet x) = Nat.card (H.neighborSet (f x)) :=
    Nat.card_congr (eqv.mapNeighborSet x)
  have low (x : Fin (Fintype.card S)) : minimumDegree p ≤ Nat.card (K.neighborSet x) := by
    apply degree0.trans
    rw [entry,entry,center 0 rfl]
    exact minimum (f x)
  exact hard ((SimpleGraph.colorable_congr eqv).mp ((cases _ order p listed) K freeK capK low fixed canonical))

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.four_colour_from_final_registry
