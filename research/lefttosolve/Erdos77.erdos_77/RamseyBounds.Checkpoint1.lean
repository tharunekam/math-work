import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Positivity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

namespace Erdos77Bounds

/-- An elementary finite Ramsey bound, proved by splitting at a vertex. -/
theorem clique_or_compl_of_card_ge_pow {α : Type*} (G : SimpleGraph α)
    (k l : ℕ) (s : Finset α) (hs : 2 ^ (k + l) ≤ s.card) :
    (∃ t ⊆ s, G.IsNClique k t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique l t) := by
  classical
  induction k generalizing l s with
  | zero => exact Or.inl ⟨∅, Finset.empty_subset _, by simp⟩
  | succ k ihk =>
    induction l generalizing s with
    | zero => exact Or.inr ⟨∅, Finset.empty_subset _, by simp⟩
    | succ l ihl =>
      have hspos : 0 < s.card := lt_of_lt_of_le (by positivity) hs
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hspos
      let a := (s.erase v).filter (G.Adj v)
      let b := (s.erase v).filter (fun w => ¬ G.Adj v w)
      have hab : a.card + b.card = s.card - 1 := by
        dsimp [a, b]
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hs' : 2 * 2 ^ (k + l + 1) ≤ s.card := by
        rw [show k + 1 + (l + 1) = (k + l + 1) + 1 by omega, pow_succ] at hs
        simpa only [Nat.mul_comm] using hs
      have hsplit : 2 ^ (k + l + 1) ≤ a.card ∨ 2 ^ (k + l + 1) ≤ b.card := by
        omega
      have has : a ⊆ s := fun w hw =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      have hbs : b ⊆ s := fun w hw =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      rcases hsplit with ha | hb
      · have ha' : 2 ^ (k + (l + 1)) ≤ a.card := by simpa [Nat.add_assoc] using ha
        rcases ihk (l + 1) a ha' with ⟨t, hta, ht⟩ | ⟨t, hta, ht⟩
        · left
          refine ⟨insert v t, Finset.insert_subset hv (hta.trans has), ht.insert ?_⟩
          intro w hw
          exact (Finset.mem_filter.mp (hta hw)).2
        · exact Or.inr ⟨t, hta.trans has, ht⟩
      · have hb' : 2 ^ (k + 1 + l) ≤ b.card := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
        rcases ihl b hb' with ⟨t, htb, ht⟩ | ⟨t, htb, ht⟩
        · exact Or.inl ⟨t, htb.trans hbs, ht⟩
        · right
          refine ⟨insert v t, Finset.insert_subset hv (htb.trans hbs), ht.insert ?_⟩
          intro w hw
          have hw' := Finset.mem_filter.mp (htb hw)
          exact ⟨(Finset.mem_erase.mp hw'.1).1.symm, hw'.2⟩

/-- A concrete witness that the set defining the exact pinned Ramsey number is nonempty. -/
theorem classicalRamsey_witness (k l : ℕ) :
    ∀ G : SimpleGraph (Fin (2 ^ (k + l))),
      (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ := by
  intro G
  have h := clique_or_compl_of_card_ge_pow G k l Finset.univ (by simp)
  rcases h with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp ht.not_cliqueFree)
  · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained l).mp ht.not_cliqueFree)

theorem classicalRamsey_le_pow (k l : ℕ) :
    SimpleGraph.classicalRamsey k l ≤ 2 ^ (k + l) := by
  exact Nat.sInf_le (classicalRamsey_witness k l)

theorem diagonalRamsey_le_four_pow (k : ℕ) :
    SimpleGraph.diagonalRamsey k ≤ 4 ^ k := by
  have h := classicalRamsey_le_pow k k
  simpa [SimpleGraph.diagonalRamsey, pow_add, ← mul_pow] using h

theorem le_diagonalRamsey (k : ℕ) : k ≤ SimpleGraph.diagonalRamsey k := by
  unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  apply le_csInf
  · exact ⟨2 ^ (k + k), classicalRamsey_witness k k⟩
  · intro n hn
    rcases hn (⊤ : SimpleGraph (Fin n)) with h | h
    · simpa using Fintype.card_le_of_injective h.some.toEmbedding h.some.toEmbedding.injective
    · simpa using Fintype.card_le_of_injective h.some.toEmbedding h.some.toEmbedding.injective

#print axioms clique_or_compl_of_card_ge_pow
#print axioms classicalRamsey_witness
#print axioms diagonalRamsey_le_four_pow
#print axioms le_diagonalRamsey

end Erdos77Bounds
