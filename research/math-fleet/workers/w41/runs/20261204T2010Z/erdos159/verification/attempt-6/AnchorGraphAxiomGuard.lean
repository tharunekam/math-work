import C4AnchorGraph

/-! Independent exact-type and axiom checks for the actual graph wrapper. -/

open SimpleGraph Erdos159Research

-- Full interface: arbitrary ambient type and arbitrary finite B and T.
example {V : Type*} (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (B T : Finset V) (r : ℕ) (hr : 2 ≤ r)
    (hdegree : ∀ b ∈ B, r ≤ (neighborsInFinset G T b).card)
    (hsmall : T.card < r ^ 2) : B.card ≤ T.card :=
  c4free_anchor_card_le_of_card_lt_sq G hC4 B T r hr hdegree hsmall

-- Check that the support is exactly the filter by the original adjacency.
example {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (B T : Finset V) (r : ℕ) (hr : 2 ≤ r)
    (hdegree : ∀ b ∈ B, r ≤ (T.filter (fun i => G.Adj b i)).card)
    (hsmall : T.card < r ^ 2) : B.card ≤ T.card := by
  apply c4free_anchor_card_le_of_card_lt_sq G hC4 B T r hr _ hsmall
  intro b hb
  have hsupport : neighborsInFinset G T b = T.filter (fun i => G.Adj b i) := by
    ext i
    simp only [mem_neighborsInFinset, Finset.mem_filter]
  rw [hsupport]
  exact hdegree b hb

#print axioms Erdos159Research.mem_neighborsInFinset
#print axioms Erdos159Research.neighborsInFinset_subset
#print axioms Erdos159Research.neighborsInFinset_inter_card_le_one_of_common_unique
#print axioms Erdos159Research.neighborsInFinset_inter_card_le_one
#print axioms Erdos159Research.c4free_anchor_card_le_of_card_lt_sq
