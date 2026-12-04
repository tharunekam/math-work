import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

open Filter
open scoped Topology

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


/-- The minimum defining the exact off-diagonal Ramsey number is attained. -/
theorem classicalRamsey_attained (k l : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.classicalRamsey k l))) :
    (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ := by
  have h := Nat.sInf_mem
    (s := {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin l)).IsContained Cᶜ})
    ⟨2 ^ (k + l), classicalRamsey_witness k l⟩
  exact h G

/-- Every smaller order has a graph avoiding the two requested clique sizes. -/
theorem exists_ramseyFree_of_lt {n k l : ℕ}
    (hn : n < SimpleGraph.classicalRamsey k l) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l := by
  classical
  have h : ¬ ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
        (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ :=
    Nat.notMem_of_lt_sInf hn
  obtain ⟨G, hG⟩ := not_forall.mp h
  refine ⟨G, ?_, ?_⟩
  · by_contra hc
    exact hG (Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hc))
  · by_contra hc
    exact hG (Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained l).mp hc))

/-- The attained Ramsey property transports to every sufficiently large finite vertex type. -/
theorem classicalRamsey_property_of_card {α : Type*} [Fintype α] (k l : ℕ)
    (hcard : SimpleGraph.classicalRamsey k l ≤ Fintype.card α) (G : SimpleGraph α) :
    (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (SimpleGraph.classicalRamsey k l)) ≤ Fintype.card α by
      simpa using hcard)
  let f := SimpleGraph.Embedding.comap e G
  rcases classicalRamsey_attained k l (G.comap e) with h | h
  · exact Or.inl (h.trans f.isContained)
  · exact Or.inr (h.trans (SimpleGraph.Embedding.complEquiv f).isContained)

/-- There is no diagonal Ramsey avoider on a vertex type of order at least the threshold. -/
theorem diagonalRamsey_property_of_card {α : Type*} [Fintype α] (k : ℕ)
    (hcard : SimpleGraph.diagonalRamsey k ≤ Fintype.card α) (G : SimpleGraph α) :
    ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  rcases classicalRamsey_property_of_card k k hcard G with h | h
  · exact fun hG => h.not_cliqueFree hG.1
  · exact fun hG => h.not_cliqueFree hG.2

private theorem clique_subset_of_copy {α : Type*} (G : SimpleGraph α)
    (s : Finset α) (k : ℕ)
    (f : SimpleGraph.Copy (SimpleGraph.completeGraph (Fin k)) G)
    (hf : ∀ v, f v ∈ s) :
    ∃ t ⊆ s, G.IsNClique k t := by
  classical
  refine ⟨Finset.univ.map f.toEmbedding, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact hf w
  · simpa using SimpleGraph.isNClique_map_copy_top f

/-- The exact off-diagonal Ramsey threshold works inside any finite vertex subset. -/
theorem clique_or_compl_of_classicalRamsey_le_card {α : Type*}
    (G : SimpleGraph α) (k l : ℕ) (s : Finset α)
    (hs : SimpleGraph.classicalRamsey k l ≤ s.card) :
    (∃ t ⊆ s, G.IsNClique k t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique l t) := by
  classical
  have hcard : SimpleGraph.classicalRamsey k l ≤ Fintype.card (s : Set α) := by
    simpa using hs
  rcases classicalRamsey_property_of_card k l hcard (G.induce (s : Set α)) with h | h
  · left
    exact clique_subset_of_copy G s k
      ((SimpleGraph.Embedding.induce (s : Set α)).toCopy.comp h.some)
      (fun v => (h.some v).property)
  · right
    exact clique_subset_of_copy Gᶜ s l
      ((SimpleGraph.Embedding.complEquiv
        (SimpleGraph.Embedding.induce (G := G) (s : Set α))).toCopy.comp h.some)
      (fun v => (h.some v).property)

/-- A critical diagonal avoider exists one vertex below the Ramsey threshold. -/
theorem exists_critical_graph {k : ℕ} (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k - 1)),
      G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  apply exists_ramseyFree_of_lt
  change SimpleGraph.diagonalRamsey k - 1 < SimpleGraph.diagonalRamsey k
  have h := le_diagonalRamsey k
  omega

/-- The exact normalized sequence in Erdős 77, without its unknown answer declaration. -/
noncomputable def normalizedRamseyRoot (k : ℕ) : ℝ :=
  (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))

theorem normalizedRamseyRoot_nonneg (k : ℕ) : 0 ≤ normalizedRamseyRoot k := by
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem normalizedRamseyRoot_mem_Icc (k : ℕ) : normalizedRamseyRoot k ∈ Set.Icc (1 : ℝ) 4 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [normalizedRamseyRoot]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN : 1 ≤ SimpleGraph.diagonalRamsey k := (Nat.succ_le_of_lt hk).trans (le_diagonalRamsey k)
  constructor
  · exact Real.one_le_rpow (by exact_mod_cast hkN) (by positivity)
  · have hu : (SimpleGraph.diagonalRamsey k : ℝ) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast diagonalRamsey_le_four_pow k
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg (SimpleGraph.diagonalRamsey k)) hu
      (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
    have heq : ((4 : ℝ) ^ k) ^ (1 / (k : ℝ)) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      simp [hkR.ne']
    exact hp.trans_eq heq

/-- Every subsequence of the exact normalized Ramsey sequence has a convergent
subsequence, and the extracted limit lies in the explicit interval `[1,4]`. -/
theorem normalizedRamseyRoot_subsequence_compact (ψ : ℕ → ℕ) :
    ∃ L ∈ Set.Icc (1 : ℝ) 4, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n => normalizedRamseyRoot (ψ (φ n))) atTop (𝓝 L) := by
  simpa [Function.comp_def] using
    (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 4)).tendsto_subseq
      (fun n => normalizedRamseyRoot_mem_Icc (ψ n))

theorem normalizedRamseyRoot_exists_subsequential_limit :
    ∃ L ∈ Set.Icc (1 : ℝ) 4, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n => normalizedRamseyRoot (φ n)) atTop (𝓝 L) := by
  simpa using normalizedRamseyRoot_subsequence_compact id

#print axioms clique_or_compl_of_card_ge_pow
#print axioms classicalRamsey_witness
#print axioms diagonalRamsey_le_four_pow
#print axioms le_diagonalRamsey
#print axioms classicalRamsey_attained
#print axioms exists_ramseyFree_of_lt
#print axioms diagonalRamsey_property_of_card
#print axioms clique_or_compl_of_classicalRamsey_le_card
#print axioms exists_critical_graph

#print axioms normalizedRamseyRoot_nonneg
#print axioms normalizedRamseyRoot_mem_Icc
#print axioms normalizedRamseyRoot_subsequence_compact
#print axioms normalizedRamseyRoot_exists_subsequential_limit

end Erdos77Bounds
