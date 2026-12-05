import W390AnchoredWitness
import W390BlowupCounts
import W390HeavyTransfer
import W390PrescribedClasses

/-! Fin n hosts exhibiting the quartic obstruction to simultaneous removal. -/

namespace W390AnchoredBlowup

open W390AnchoredWitness W390Representatives W390WeightedTransversals
open W390WeightedBlowup W390Clone W390BlowupCounts

/-- Four light classes of size q and five heavy classes of size M give q⁴
single-edge four-sets. Every clean repair changes at least qM² triples. -/
theorem exists_host (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M) :
    ∃ G : Finset (Finset (Fin (4*q + 5*M))), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧ (W390.singleFour G).card = q^4 ∧
      ∀ H : Finset (Finset (Fin (4*q + 5*M))), H ⊆ Finset.univ.powersetCard 3 →
        W390Structure.Clean H → q*M^2 ≤ (G \ H).card + (H \ G).card := by
  have heavy_card : heavy.card = 5 := by decide +kernel
  have exceptional_card : exceptional.card = 4 := by decide +kernel
  have disj : Disjoint exceptional heavy := by decide +kernel
  have total : (Fintype.card Vertex - heavy.card) * q + heavy.card * M = 4*q + 5*M := by
    norm_num [heavy_card, Vertex]
  obtain ⟨c, sizes⟩ := W390PrescribedClasses.two_size_coloring heavy q M (4*q + 5*M) total
  have pos (i) : 0 < Fintype.card (Fiber c i) := by rw [sizes]; split <;> omega
  have weight_exceptional : weight c exceptional = q^4 := by
    calc
      _ = ∏ _i ∈ exceptional, q := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [sizes, if_neg ((Finset.disjoint_left.mp disj) hi)]
      _ = _ := by simp [exceptional_card]
  refine ⟨pull c witness, pull_uniform c witness, free_pull c witness witness_uniform witness_free,
    (unique_single_count c pos witness witness_uniform exceptional witness_singleFour).trans
      weight_exceptional, ?_⟩
  intro H hH cleanH
  rw [← edits_card]
  exact W390HeavyTransfer.two_heavy_lower c heavy q M hq hqM sizes witness witness_uniform
    (fun B hB hc => boundary_edit B hB ((cleanOn_univ_iff B hB).mp hc)) H hH
      ((cleanOn_univ_iff H hH).mpr cleanH)

end W390AnchoredBlowup
