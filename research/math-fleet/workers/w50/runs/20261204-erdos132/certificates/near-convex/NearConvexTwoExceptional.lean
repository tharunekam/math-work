import NearConvexRigidity

namespace Erdos132.NearConvex

open Finset
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- On an even set, two exceptional sites are allowed whenever a known rare
length either has two witnesses or disappears on the strictly convex subset. -/
theorem two_rare_even_two_outliers (A C : Finset Plane) (min : 5 ≤ A.card)
    (even : A.card % 2 = 0) (sub : C ⊆ A) (near : A.card ≤ C.card+2)
    (strict : extreme C) {d : ℝ} (rare_d : d ∈ rareDistances A)
    (witness : 2 ≤ pairMultiplicity A d ∨ d ∉ spectrum C) :
    2 ≤ (rareDistances A).card := by
  classical
  by_cases small : A.card ≤ 8
  · exact SmallCardinalities.five_through_eight A min small
  by_cases ten : A.card=10
  · exact (NineTenComplete.nine_and_ten.2 A ten).2
  have big : 12 ≤ A.card := by omega
  by_contra! failure
  have only : (rareDistances A).card ≤ 1 := by omega
  have budget := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card + A.card/2 at budget
  have incl := Finset.card_le_card (spectrum_mono sub)
  have few : (spectrum C).card ≤ C.card/2 := by
    by_contra! wide
    have tight : (spectrum A).card=A.card/2 := by omega
    obtain ⟨x,represented,once⟩ := AngularChordMultiplicity.singleton_of_tight
      (by omega : 1 ≤ A.card/2) (by omega : A.card=2*(A.card/2)) tight only
    have rare_x : x ∈ rareDistances A := Finset.mem_filter.mpr
      ⟨represented,CollinearRare.realized_pos represented,by omega⟩
    have same : x=d := by
      by_contra ne
      have two := Finset.one_lt_card.mpr ⟨x,rare_x,d,rare_d,ne⟩
      omega
    subst x
    have absent : d ∉ spectrum C := witness.resolve_left (by omega)
    have proper : spectrum C ⊆ (spectrum A).erase d := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => absent (h ▸ hz),spectrum_mono sub hz⟩
    have less := Finset.card_le_card proper
    rw [Finset.card_erase_of_mem represented] at less
    omega
  obtain ⟨B,bc,close,o,r,positive,shell⟩ := convex_core C strict (by omega) few
  have yes := TwoThirdsCircle.two_rare A B o r min (fun ⦃x⦄ hx => sub (bc hx))
    positive shell (by omega)
  omega

#print axioms two_rare_even_two_outliers
end Erdos132.NearConvex
