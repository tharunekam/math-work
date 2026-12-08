import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A positive 21-vertex diagram in the original search forces three
degree-two vertices. All 54 missing incident edges close a concrete ring. -/

namespace W402.ThreeRows
open SimpleGraph

abbrev V := Fin 21
private abbrev Entry := Nat × List V

def rows : List Nat := [38,4101,11,20,40,81,160,320,640,3328,18944,5632,10242,20480,41984,81920,163840,327680,655360,1310720,524288]
def known (u v : V) : Bool := (rows[u.val]?.getD 0).testBit v.val
private def source (i : Fin 3) : V := ([3,7,8] : List V)[i.val]?.getD 0
private def data : List (List Entry) := [
  [(2,[3,2,1,0]), (2,[3,2,0,1]), (2,[]), (2,[]), (2,[]), (2,[3,2,0,5]), (2,[3,4,5,6]), (3,[3,2,1,12,11,9,8,7]), (3,[3,2,0,1,12,11,9,8]), (3,[3,2,0,1,12,11,10,9]), (3,[3,2,0,1,12,11,9,10]), (3,[3,2,1,12,13,14,10,11]), (2,[3,2,1,12]), (3,[3,2,1,12,11,10,14,13]), (3,[3,2,0,1,12,11,10,14]), (3,[3,2,0,1,12,13,14,15]), (3,[3,2,1,12,13,14,15,16]), (4,[3,2,0,5,6,7,8,9,10,11,12,13,14,15,16,17]), (4,[3,2,0,5,6,7,8,9,11,12,13,14,15,16,17,18]), (4,[3,2,0,5,6,7,8,9,11,10,14,15,16,17,18,19]), (4,[3,2,0,5,6,7,8,9,10,14,15,16,17,18,19,20])],
  [(2,[7,6,5,0]), (3,[7,6,5,4,3,2,0,1]), (3,[7,8,9,10,11,12,1,2]), (3,[7,8,9,11,12,1,2,3]), (2,[7,6,5,4]), (3,[7,8,9,11,12,1,0,5]), (2,[]), (2,[]), (2,[]), (3,[7,6,5,0,1,12,11,9]), (2,[7,8,9,10]), (2,[7,8,9,11]), (3,[7,6,5,4,3,2,1,12]), (3,[7,6,5,0,2,1,12,13]), (3,[7,6,5,0,1,12,13,14]), (3,[7,8,9,11,12,13,14,15]), (3,[7,8,9,11,10,14,15,16]), (3,[7,8,9,10,14,15,16,17]), (4,[7,6,5,4,3,2,0,1,12,11,10,14,15,16,17,18]), (4,[7,6,5,0,2,1,12,11,9,10,14,15,16,17,18,19]), (4,[7,6,5,0,1,12,11,9,10,14,15,16,17,18,19,20])],
  [(3,[8,7,6,5,4,3,2,0]), (3,[8,7,6,5,4,3,2,1]), (3,[8,9,10,11,12,1,0,2]), (3,[8,7,6,5,0,1,2,3]), (3,[8,7,6,5,0,2,3,4]), (2,[8,7,6,5]), (3,[8,9,11,12,1,0,5,6]), (2,[]), (2,[]), (2,[]), (2,[8,9,11,10]), (2,[8,9,10,11]), (2,[8,9,11,12]), (3,[8,7,6,5,0,1,12,13]), (2,[8,9,10,14]), (3,[8,9,10,11,12,13,14,15]), (3,[8,9,11,12,13,14,15,16]), (3,[8,9,11,10,14,15,16,17]), (3,[8,9,10,14,15,16,17,18]), (4,[8,7,6,5,0,1,12,11,9,10,14,15,16,17,18,19]), (4,[8,7,6,5,0,1,12,11,10,14,15,16,17,18,19,20])]]

private def witness (i : Fin 3) (v : V) : Entry :=
  ((data[i.val]?.getD [])[v.val]?).getD (2,[])

private def image (p : Entry) (i : Fin (2^p.1)) : V := p.2[i.val]?.getD 0

private def Valid (u v : V) (p : Entry) : Prop :=
  2 ≤ p.1 ∧ (∀ i j, image p i = image p j → i = j) ∧
    ∀ i j, (cycleGraph (2^p.1)).Adj i j →
      known (image p i) (image p j) = true ∨
      (image p i = u ∧ image p j = v) ∨ (image p i = v ∧ image p j = u)

private instance (u v : V) (p : Entry) : Decidable (Valid u v p) := by
  unfold Valid
  infer_instance

private def RowValid (i : Fin 3) : Prop :=
  ∀ v : V, source i ≠ v → known (source i) v = false → Valid (source i) v (witness i v)

private instance (i : Fin 3) : Decidable (RowValid i) := by
  unfold RowValid
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row0 : RowValid 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row1 : RowValid 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row2 : RowValid 2 := by decide +kernel

private theorem good (i : Fin 3) : RowValid i := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2

private theorem impossible_edge (G : SimpleGraph V)
    (preserve : ∀ x y, known x y = true → G.Adj x y)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G)
    {u v : V} (p : Entry) (checked : Valid u v p) : ¬ G.Adj u v := by
  intro edge
  obtain ⟨large, unique, covered⟩ := checked
  apply free p.1 large
  refine ⟨⟨⟨image p, ?_⟩, unique⟩⟩
  intro i j adj
  rcases covered i j adj with present | forward | backward
  · exact preserve _ _ present
  · simpa only [forward.1, forward.2] using edge
  · simpa only [backward.1, backward.2] using edge.symm

/-- Every realization of event 18363 contains a forbidden cycle under the
original hypothesis that at most two vertices can have degree below three. -/
theorem obstruction (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (few : M.card ≤ 2) (ordinary : ∀ x ∉ M, 3 ≤ G.degree x)
    (preserve : ∀ x y, known x y = true → G.Adj x y) :
    ∃ k : Nat, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra! free
  have two : ∀ i : Fin 3, (Finset.univ.filter fun v : V => known (source i) v = true).card = 2 := by
    decide +kernel
  have low (i : Fin 3) : G.degree (source i) ≤ 2 := by
    have incl : G.neighborFinset (source i) ⊆
        Finset.univ.filter (fun v : V => known (source i) v = true) := by
      intro v member
      have edge := (G.mem_neighborFinset _ _).mp member
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      cases hit : known (source i) v with
      | true => rfl
      | false => exact False.elim (impossible_edge G preserve free _ (good i v edge.ne hit) edge)
    simpa only [SimpleGraph.card_neighborFinset_eq_degree, two] using Finset.card_le_card incl
  have marked (i : Fin 3) : source i ∈ M := by
    by_contra absent
    have upper := low i
    have lower := ordinary (source i) absent
    omega
  have injective : Function.Injective source := by
    change ∀ i j : Fin 3, source i = source j → i = j
    decide +kernel
  let names : Fin 3 ↪ V := ⟨source,injective⟩
  have incl : Finset.univ.map names ⊆ M := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact marked i
  have large := (Finset.card_le_card incl).trans few
  have contradiction : 3 ≤ 2 := by
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using large
  omega

end W402.ThreeRows

#print axioms W402.ThreeRows.obstruction
