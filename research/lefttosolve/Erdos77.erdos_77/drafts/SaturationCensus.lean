import ExtensionPatterns
import PatternCover

/-!
Local one-vertex saturation requires at least `2^n` monochromatic `n`-cliques.
The exact diagonal Ramsey threshold supplies saturation for actual critical
graphs. These are finite census statements, not an asymptotic Ramsey result.
-/

namespace Erdos77Saturation

open Erdos77Deletion Erdos77Extension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A locally unextendable two-color avoider has at least `2^n` smaller
monochromatic cliques, counted separately in the two colors. -/
theorem pow_le_clique_count_of_no_extension {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ A : Finset V,
      ¬ ((extension G A).CliqueFree (n + 1) ∧
        (extension G A)ᶜ.CliqueFree (n + 1))) :
    2 ^ n ≤ (cliquesIn G Finset.univ n).card +
      (cliquesIn Gᶜ Finset.univ n).card := by
  classical
  apply Erdos77PatternCover.pow_le_card_add_card_of_cover Finset.univ
    (cliquesIn G Finset.univ n) (cliquesIn Gᶜ Finset.univ n) n
  · intro S hS
    have hs := (mem_cliquesIn G Finset.univ S n).mp hS
    exact ⟨hs.1, hs.2.card_eq⟩
  · intro T hT
    have ht := (mem_cliquesIn Gᶜ Finset.univ T n).mp hT
    exact ⟨ht.1, ht.2.card_eq⟩
  · intro A _
    exact patterns_cover_of_no_extension hG hGc hExtension A

/-- The universal property at the next vertex cardinality implies the census bound. -/
theorem pow_le_clique_count_of_no_larger_graph {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1))) :
    2 ^ n ≤ (cliquesIn G Finset.univ n).card +
      (cliquesIn Gᶜ Finset.univ n).card := by
  exact pow_le_clique_count_of_no_extension hG hGc
    (fun A => hExtension (extension G A))

/-- Exact Ramsey attainment supplies the extension obstruction whenever the
next order reaches the Ramsey number. -/
theorem pow_le_clique_count_of_ramsey_card {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hcard : SimpleGraph.diagonalRamsey (n + 1) ≤ Fintype.card V + 1) :
    2 ^ n ≤ (cliquesIn G Finset.univ n).card +
      (cliquesIn Gᶜ Finset.univ n).card := by
  apply pow_le_clique_count_of_no_larger_graph hG hGc
  intro H
  apply Erdos77Bounds.diagonalRamsey_property_of_card (n + 1) _ H
  simpa only [Fintype.card_option] using hcard

/-- The exponential census bound holds for every actual diagonal critical graph. -/
theorem diagonal_critical_clique_count (n : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)))
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1)) :
    2 ^ n ≤ (cliquesIn G Finset.univ n).card +
      (cliquesIn Gᶜ Finset.univ n).card := by
  apply pow_le_clique_count_of_ramsey_card hG hGc
  have hR : 1 ≤ SimpleGraph.diagonalRamsey (n + 1) :=
    (Nat.succ_le_succ (Nat.zero_le n)).trans
      (Erdos77Bounds.le_diagonalRamsey (n + 1))
  simp only [Fintype.card_fin, Nat.sub_add_cancel hR, le_refl]

/-- The exact critical order has graph witnesses, so the census assertion is not vacuous. -/
theorem exists_diagonal_critical_clique_count (n : ℕ) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)),
      G.CliqueFree (n + 1) ∧ Gᶜ.CliqueFree (n + 1) ∧
        2 ^ n ≤ (cliquesIn G Finset.univ n).card +
          (cliquesIn Gᶜ Finset.univ n).card := by
  obtain ⟨G, hG, hGc⟩ := Erdos77Bounds.exists_critical_graph (Nat.succ_pos n)
  exact ⟨G, hG, hGc, diagonal_critical_clique_count n G hG hGc⟩

/-- A smaller census guarantees a choice of neighbors for a new vertex that
preserves clique-freeness in both colors. -/
theorem exists_extension_of_clique_count_lt {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hcount : (cliquesIn G Finset.univ n).card +
      (cliquesIn Gᶜ Finset.univ n).card < 2 ^ n) :
    ∃ A : Finset V, (extension G A).CliqueFree (n + 1) ∧
      (extension G A)ᶜ.CliqueFree (n + 1) := by
  classical
  by_contra h
  have hExtension : ∀ A : Finset V,
      ¬ ((extension G A).CliqueFree (n + 1) ∧
        (extension G A)ᶜ.CliqueFree (n + 1)) := by
    intro A hA
    exact h ⟨A, hA⟩
  exact (Nat.not_le_of_lt hcount)
    (pow_le_clique_count_of_no_extension hG hGc hExtension)

/-- The extension-existence conclusion explicitly retains every edge among
the old vertices; it is not merely the existence of some unrelated larger graph. -/
theorem exists_graph_extension_of_clique_count_lt {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hcount : (cliquesIn G Finset.univ n).card +
      (cliquesIn Gᶜ Finset.univ n).card < 2 ^ n) :
    ∃ H : SimpleGraph (Option V),
      (∀ v w : V, H.Adj (some v) (some w) ↔ G.Adj v w) ∧
      H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1) := by
  obtain ⟨A, hA, hAc⟩ := exists_extension_of_clique_count_lt hG hGc hcount
  exact ⟨extension G A, extension_adj_some G A, hA, hAc⟩

end Erdos77Saturation

#print axioms Erdos77Saturation.pow_le_clique_count_of_no_extension
#print axioms Erdos77Saturation.pow_le_clique_count_of_no_larger_graph
#print axioms Erdos77Saturation.pow_le_clique_count_of_ramsey_card
#print axioms Erdos77Saturation.diagonal_critical_clique_count
#print axioms Erdos77Saturation.exists_diagonal_critical_clique_count
#print axioms Erdos77Saturation.exists_extension_of_clique_count_lt
#print axioms Erdos77Saturation.exists_graph_extension_of_clique_count_lt
