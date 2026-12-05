import GraphCut
import FactorCut
import Mathlib

/-! Two-path counting and the actual deletion-demand schedule. The two-path
count adapts W18Counting at 4e082ebdf451618f61372b3502da95a1234d7dc0. -/
namespace Ramsey552.GraphDegree
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

/-- The two-step neighborhoods based at distinct neighbors of a fixed vertex,
with the original vertex deleted, are pairwise disjoint. -/
theorem deleted_neighbor_sets_disjoint (hC4 : ¬ (cycleGraph 4).IsContained G)
    (v : V) :
    (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => (G.neighborFinset u).erase v) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hax hbx
  have hax' := (Finset.mem_erase.mp hax).2
  have hbx' := (Finset.mem_erase.mp hbx).2
  have heq : v = x := GraphCut.common_neighbor_unique G hC4 hab
    ((G.mem_neighborFinset v a).mp ha).symm ((G.mem_neighborFinset v b).mp hb).symm
    ((G.mem_neighborFinset a x).mp hax') ((G.mem_neighborFinset b x).mp hbx')
  exact (Finset.mem_erase.mp hax).1 heq.symm

/-- At most `N-1` distinct nonreturning walks of length two start at a fixed
vertex in a C₄-free graph. This is the local degree-capacity inequality. -/
theorem neighbor_degree_capacity (hC4 : ¬ (cycleGraph 4).IsContained G) (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1 := by
  have hcard :
      ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card =
        ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    rw [Finset.card_biUnion (deleted_neighbor_sets_disjoint G hC4 v)]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr
      ((G.mem_neighborFinset v u).mp hu).symm), G.card_neighborFinset_eq_degree]
  rw [← hcard]
  calc
    _ ≤ (Finset.univ.erase v).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxu).1, Finset.mem_univ x⟩
    _ = Fintype.card V - 1 := by simp

/-- Every vertex in a nonempty graph has room for its distinct nonreturning
walks of length two in the complementary N−1 vertices. -/
theorem local_degree_bound (free : ¬ (cycleGraph 4).IsContained G) (d : Nat)
    (lower : ∀ v, d ≤ G.degree v) (v : V) : G.degree v * (d-1) < Fintype.card V := by
  have h : G.degree v * (d-1) ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    calc
      _ = ∑ _u ∈ G.neighborFinset v, (d-1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u _ => Nat.sub_le_sub_right (lower u) 1)
  have upper := h.trans (neighbor_degree_capacity G free v)
  letI : Nonempty V := ⟨v⟩
  have pos := Fintype.card_pos (α := V)
  omega

/-- At the scheduled even factor degree, every actual deletion demand lies
between one and a constant depending solely on the square-root loss. -/
theorem demands (c : Nat) : ∃ B : Nat, ∀ n ≥ B,
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬ (cycleGraph 4).IsContained G →
    (∀ v, n.sqrt ≤ G.degree v + c) →
    let k := 2*((n.sqrt-c-1)/2)
    0 < k ∧ k%2=0 ∧ ∀ v, 1 ≤ G.degree v-k ∧ G.degree v-k ≤ 2*(c+1)+4 := by
  obtain ⟨B, hb⟩ := Erdos552.FactorCut.scheduledDemands c
  refine ⟨B, ?_⟩
  intro n hn G _ free low
  obtain ⟨hk,even,_,_,_,demand⟩ := hb n hn
  have lower (v : Fin n) : n.sqrt-c ≤ G.degree v := by have := low v; omega
  refine ⟨hk,even, fun v => demand (G.degree v) (lower v) ?_⟩
  simpa using local_degree_bound G free (n.sqrt-c) lower v

end Ramsey552.GraphDegree

#print axioms Ramsey552.GraphDegree.local_degree_bound
#print axioms Ramsey552.GraphDegree.demands
