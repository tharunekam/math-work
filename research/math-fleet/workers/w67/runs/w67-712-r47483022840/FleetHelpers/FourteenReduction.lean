import FleetHelpers.CyclicBlocks
import FleetHelpers.RoundedDeletion
import FleetHelpers.VertexDeletion
import FleetHelpers.FiniteClique

namespace FleetHelpers.FourteenReduction

open Finset FleetHelpers.VertexDeletion

theorem exact_five : Hypergraph.cliqueExtremalNumber 5 3 4 = 7 := by
  have four : Hypergraph.cliqueExtremalNumber 4 3 4 ≤ 3 := by
    rw [FleetHelpers.cliqueExtremalNumber_on_clique_size]
    decide
  exact le_antisymm (RoundedDeletion.bound_spec (by decide : 3 ≤ 4) four 1)
    (CyclicBlocks.finite_bound 1 2 2)

theorem cyclic_lower :
    174 ≤ Hypergraph.cliqueExtremalNumber 13 3 4 ∧
    220 ≤ Hypergraph.cliqueExtremalNumber 14 3 4 ∧
    275 ≤ Hypergraph.cliqueExtremalNumber 15 3 4 :=
  ⟨CyclicBlocks.finite_bound 4 4 5,CyclicBlocks.finite_bound 4 5 5,CyclicBlocks.finite_bound 5 5 5⟩

theorem two_options (h13 : Hypergraph.cliqueExtremalNumber 13 3 4 ≤ 174) :
    Hypergraph.cliqueExtremalNumber 14 3 4 = 220 ∨ Hypergraph.cliqueExtremalNumber 14 3 4 = 221 := by
  have hi : Hypergraph.cliqueExtremalNumber 14 3 4 ≤ 221 :=
    RoundedDeletion.bound_spec (by decide : 3 ≤ 13) h13 1
  have lo := cyclic_lower.2.1
  omega

theorem fifteen_of_fourteen (h14 : Hypergraph.cliqueExtremalNumber 14 3 4 ≤ 220) :
    Hypergraph.cliqueExtremalNumber 15 3 4 = 275 :=
  le_antisymm (RoundedDeletion.bound_spec (by decide : 3 ≤ 14) h14 1) cyclic_lower.2.2

/-- A 221-edge exception has at least nine extremal thirteen-vertex deletions. -/
theorem nine_maximizing_deletions (h13 : Hypergraph.cliqueExtremalNumber 13 3 4 ≤ 174)
    (H : Finset (Finset (Fin 14))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) (hc : H.card = 221) :
    9 ≤ (univ.filter (fun v : Fin 14 => (eraseVertex v H 3).card = 174)).card := by
  let d (v : Fin 14) := (eraseVertex v H 3).card
  have cap (v : Fin 14) : d v ≤ 174 :=
    (Blowup.card_le_extremal_of_equiv (Equiv.refl _) _ (eraseVertex_uniform v H) (eraseVertex_free v H hf)).trans h13
  have totals : ∑ v : Fin 14, d v = 2431 := by
    simp [d,sum_deletions H hu,hc]
  have each (v : Fin 14) : d v + (if d v ≠ 174 then 1 else 0) ≤ 174 := by
    have hv := cap v
    split <;> omega
  have all : ∑ v : Fin 14, (d v + (if d v ≠ 174 then 1 else 0)) ≤ ∑ _v : Fin 14, 174 :=
    sum_le_sum fun v _ => each v
  rw [sum_add_distrib,totals] at all
  have split := (univ : Finset (Fin 14)).card_filter_add_card_filter_not (fun v => d v = 174)
  have bits : (univ.filter (fun v : Fin 14 => ¬d v = 174)).card =
      ∑ v : Fin 14, (if d v ≠ 174 then 1 else 0) := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : d i = 174 <;> simp [h]
  rw [bits] at split
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  simp only [card_univ,Fintype.card_fin] at split
  change 9 ≤ (univ.filter fun v => d v = 174).card
  omega

end FleetHelpers.FourteenReduction
