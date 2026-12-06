import W390LinearRepair

/-! A six-vertex linear host with two different minimum-cost clean repairs. -/

namespace W390ParitySix

abbrev V := Fin 6
abbrev Graph := Finset (Finset V)

def triple (a b c : V) : Finset V := {a, b, c}

/-- Even transversals of the three pairs {0,1}, {2,3}, {4,5}. -/
def G : Graph := {triple 0 2 4, triple 0 3 5, triple 1 2 5, triple 1 3 4}

/-- All eight transversals of the same three pairs. -/
def H : Graph := {triple 0 2 4, triple 0 2 5, triple 0 3 4, triple 0 3 5,
                  triple 1 2 4, triple 1 2 5, triple 1 3 4, triple 1 3 5}

private def quartets : Graph := (Finset.univ : Finset V).powersetCard 4

private theorem check_quartet (P : Finset V → Prop) [DecidablePred P]
    (cert : quartets.filter (fun Q => ¬ P Q) = ∅)
    (Q : Finset V) (hq : Q.card = 4) : P Q := by
  by_cases hp : P Q
  · exact hp
  · have hm : Q ∈ quartets.filter (fun S => ¬ P S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq⟩, hp⟩
    rw [cert] at hm
    exact (Finset.notMem_empty _ hm).elim

set_option maxRecDepth 8192 in
theorem finite_data :
    G ⊆ Finset.univ.powersetCard 3 ∧ H ⊆ Finset.univ.powersetCard 3 ∧
    G ⊆ H ∧ G.card = 4 ∧ H.card = 8 ∧ (W390.singleFour G).card = 12 ∧
    W390.editCost G H = 4 ∧ W390.editCost G ∅ = 4 ∧ H ≠ ∅ := by decide +kernel

set_option maxRecDepth 8192 in
theorem host_linear : W390LinearRepair.Linear G := by
  apply (W390LinearRepair.linear_iff_quartets G finite_data.1).mpr
  exact check_quartet (fun S => (G.hypergraphInduce S).card ≤ 1) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem target_clean : W390Structure.Clean H := by
  apply (W390.goodOn_univ_iff H).mp
  intro Q _ hq
  exact check_quartet (fun S => ¬ S.powersetCard 3 ⊆ H ∧
    (H.hypergraphInduce S).card ≠ 1) (by decide +kernel) Q hq

/-- Adding four triples and deleting the four input triples both attain the minimum. -/
theorem two_minimizers :
    H ≠ ∅ ∧ W390Structure.Clean H ∧ W390Structure.Clean (∅ : Graph) ∧
      W390.editCost G H = 4 ∧ W390.editCost G ∅ = 4 ∧
      ∀ K : Graph, K ⊆ Finset.univ.powersetCard 3 → W390Structure.Clean K →
        4 ≤ W390.editCost G K := by
  obtain ⟨hg, _, _, count, _, _, add, del, distinct⟩ := finite_data
  refine ⟨distinct, target_clean, W390LinearRepair.empty_clean 6, add, del, ?_⟩
  intro K hK clean
  rw [← count]
  exact W390LinearRepair.card_le_edits (by decide) G K hg hK host_linear clean.2

end W390ParitySix
