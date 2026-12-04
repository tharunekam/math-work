import Support

/-!
Mixed-color pinning decreases both forbidden clique sizes. The statements here
are finite graph bounds and exact incidence identities, not a Ramsey limit claim.
-/

namespace Erdos77Mixed

open Erdos77Moments Erdos77Deletion
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices adjacent in red to every vertex of `S` and in blue to every vertex of `T`. -/
def mixedCommon (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset V :=
  commonFinset G S ∩ commonFinset Gᶜ T

@[simp] theorem mem_mixedCommon (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (v : V) :
    v ∈ mixedCommon G S T ↔
      (∀ u ∈ S, G.Adj u v) ∧ (∀ w ∈ T, Gᶜ.Adj w v) := by
  simp only [mixedCommon, Finset.mem_inter, mem_commonFinset]

/-- Overlapping red and blue pins have no mixed common neighbor. -/
theorem mixedCommon_eq_empty_of_mem_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} {u : V} (huS : u ∈ S) (huT : u ∈ T) :
    mixedCommon G S T = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hv' := (mem_mixedCommon G S T v).mp hv
  exact (hv'.2 u huT).2 (hv'.1 u huS)

/-- Red and blue pins reduce the two Ramsey targets separately and exactly. -/
theorem mixedCommon_card_le_classicalRamsey_pred (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b k l : ℕ} (hak : a ≤ k) (hbl : b ≤ l)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree l)
    (S T : Finset V) (hS : G.IsNClique a S) (hT : Gᶜ.IsNClique b T) :
    (mixedCommon G S T).card ≤ SimpleGraph.classicalRamsey (k - a) (l - b) - 1 := by
  have hred := Erdos77Common.no_clique_subset_common
    (G := G) (s := S) (c := mixedCommon G S T) (a := a) (b := k - a)
    (by simpa only [Nat.add_sub_of_le hak] using hG) hS
    (fun u hu v hv => ((mem_mixedCommon G S T v).mp hv).1 u hu)
  have hblue := Erdos77Common.no_clique_subset_common
    (G := Gᶜ) (s := T) (c := mixedCommon G S T) (a := b) (b := l - b)
    (by simpa only [Nat.add_sub_of_le hbl] using hGc) hT
    (fun u hu v hv => ((mem_mixedCommon G S T v).mp hv).2 u hu)
  by_contra h
  have hR : SimpleGraph.classicalRamsey (k - a) (l - b) ≤ (mixedCommon G S T).card := by
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G
    (k - a) (l - b) (mixedCommon G S T) hR with ⟨U, hU, hclique⟩ | ⟨U, hU, hclique⟩
  · exact hred U hU hclique
  · exact hblue U hU hclique

/-- Equally sized opposite-color pins reach a genuinely smaller diagonal Ramsey number. -/
theorem mixedCommon_card_le_diagonalRamsey_pred (G : SimpleGraph V)
    [DecidableRel G.Adj] {s k : ℕ} (hsk : s ≤ k)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k)
    (S T : Finset V) (hS : G.IsNClique s S) (hT : Gᶜ.IsNClique s T) :
    (mixedCommon G S T).card ≤ SimpleGraph.diagonalRamsey (k - s) - 1 := by
  exact mixedCommon_card_le_classicalRamsey_pred G hsk hsk hG hGc S T hS hT

#print axioms mixedCommon_eq_empty_of_mem_inter
#print axioms mixedCommon_card_le_classicalRamsey_pred
#print axioms mixedCommon_card_le_diagonalRamsey_pred

end Erdos77Mixed
