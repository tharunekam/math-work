import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The double count below is extracted from the accepted limit-existence proof in
lefttosolve2/open-math-agents at f97ead2fcafe1e6643ad7760676cbe567e7fb1a4,
proofs/Erdos712.erdos_712.variants.limit_exists.lean (Apache-2.0).
This version exposes the integer inequality so finite extrema propagate to
subsequent orders by rounding.
-/

namespace FleetHelpers.Deletion

open Finset

open scoped Classical in
private lemma extremal_le_iff {n r b : ℕ} {P : Finset (Finset (Fin n)) → Prop} :
    Hypergraph.extremalNumber n r P ≤ b ↔
      ∀ H ⊆ (univ : Finset (Fin n)).powersetCard r, P H → H.card ≤ b := by
  constructor
  · intro h H hsub hp
    refine (le_sup (f := card) ?_).trans h
    simp only [mem_filter, mem_powerset]
    exact ⟨hsub, hp⟩
  · intro h
    apply Finset.sup_le
    intro H hH
    simp only [mem_filter, mem_powerset] at hH
    exact h H hH.1 hH.2

theorem deletion_count (n r k : ℕ) (hn : r ≤ n) :
    Hypergraph.cliqueExtremalNumber (n+1) r k * (n+1-r) ≤
      (n+1) * Hypergraph.cliqueExtremalNumber n r k := by
  classical
  let ex (j : ℕ) := Hypergraph.cliqueExtremalNumber j r k
  change ex (n+1) * (n+1-r) ≤ (n+1) * ex n
  have hc : 0 < n + 1 - r := by omega
  rw [← Nat.le_div_iff_mul_le hc]
  refine extremal_le_iff.2 fun H h1 h2 => (Nat.le_div_iff_mul_le hc).2 ?_
  have hs : ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card = H.card * (n + 1 - r) := by
    simp_rw [card_filter]
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [← card_filter, show (univ.filter fun v : Fin (n + 1) => v ∉ e) = eᶜ by ext; simp,
      card_compl, Fintype.card_fin, (mem_powersetCard.1 (h1 he)).2, one_mul]
  rw [← hs]
  refine (sum_le_sum fun v _ => (?_ : (H.filter fun e => v ∉ e).card ≤ ex n)).trans_eq (by simp)
  let f := v.succAboveEmb
  let G := ((univ : Finset (Fin n)).powersetCard r).filter (·.map f ∈ H)
  have hsub : (H.filter fun e => v ∉ e) ⊆ G.image (·.map f) := fun e he => by
    rw [mem_filter] at he
    obtain ⟨u, -, rfl⟩ := subset_map_iff.1
      (show e ⊆ (univ : Finset (Fin n)).map f from fun x hx => by
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (fun h : x = v => he.2 (h ▸ hx))
        exact mem_map.2 ⟨z, mem_univ _, hz⟩)
    exact mem_image.2 ⟨u, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
      by simpa using (mem_powersetCard.1 (h1 he.1)).2⟩, he.1⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans (extremal_le_iff.1 le_rfl G (filter_subset _ _) ?_))
  rintro ⟨S, hS, hSG⟩
  refine h2 ⟨S.map f, by rw [card_map, hS], fun T hT => ?_⟩
  rw [mem_powersetCard] at hT
  obtain ⟨U, hU, rfl⟩ := subset_map_iff.1 hT.1
  rw [card_map] at hT
  exact (mem_filter.1 (hSG (mem_powersetCard.2 ⟨hU, hT.2⟩))).2

theorem upper_eight_of_seven (h : Hypergraph.cliqueExtremalNumber 7 3 4 ≤ 23) :
    Hypergraph.cliqueExtremalNumber 8 3 4 ≤ 36 := by
  have hdel : Hypergraph.cliqueExtremalNumber 8 3 4 * 5 ≤ 8 * Hypergraph.cliqueExtremalNumber 7 3 4 :=
    deletion_count 7 3 4 (by decide)
  omega

theorem upper_nine_of_eight (h : Hypergraph.cliqueExtremalNumber 8 3 4 ≤ 36) :
    Hypergraph.cliqueExtremalNumber 9 3 4 ≤ 54 := by
  have hdel := deletion_count 8 3 4 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hdel
  omega

end FleetHelpers.Deletion
