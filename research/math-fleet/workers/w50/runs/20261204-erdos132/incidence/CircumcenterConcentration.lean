import PopularCircumcenters

namespace Erdos132.CircumcenterConcentration

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (deg row)
open Erdos132.PopularCircumcenters (popular centers popular_incidence)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- The exceptional sites need only be counted at popular radii, provided
one pin has at most two neighbors at each realized distance. -/
theorem one_pin (A : Finset Plane) {x : Plane} (hx : x∈A)
    (cap : ∀ d ∈ spectrum A, deg A x d ≤ 2) :
    A.card-1 ≤ 2*((centers A (popular A)).card+1)*(rareDistances A).card := by
  have pin : A.card-1 ≤ 2*(spectrum A).card := calc
    _ = ∑ d ∈ spectrum A, deg A x d := (row A hx).symm
    _ ≤ ∑ _d ∈ spectrum A, 2 := sum_le_sum cap
    _ = _ := by simp [Nat.mul_comm]
  have incl : rareDistances A ⊆ spectrum A := filter_subset _ _
  have partition := card_sdiff_add_card_eq_card incl
  change (popular A).card+(rareDistances A).card=(spectrum A).card at partition
  rw [←partition] at pin
  exact PopularCenterBudget.with_ordinary_pin _ _ _ _
    (popular_incidence A (popular A) (fun _ h => h)) pin

/-- With one rare colour, if at most half the sites have three neighbors
at that colour, at least (N−3)/2 sites have three neighbors at a popular radius. -/
theorem one_rare (A : Finset Plane) (few : (rareDistances A).card ≤ 1)
    (sparse : 2*(centers A (rareDistances A)).card ≤ A.card) :
    A.card ≤ 2*(centers A (popular A)).card+3 := by
  classical
  let P := centers A (popular A)
  let T := centers A (rareDistances A)
  by_cases cover : A ⊆ P∪T
  · have union := (card_le_card cover).trans (card_union_le P T)
    change 2*T.card ≤ A.card at sparse
    change A.card ≤ 2*P.card+3
    omega
  · obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp cover
    have cap (d : ℝ) (hd : d∈spectrum A) : deg A x d ≤ 2 := by
      by_contra! large
      apply miss
      by_cases r : d∈rareDistances A
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,d,r,large⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,d,mem_sdiff.mpr ⟨hd,r⟩,large⟩)
    have bound := one_pin A hx cap
    have times := Nat.mul_le_mul_left (2*(P.card+1)) few
    change A.card-1 ≤ 2*(P.card+1)*(rareDistances A).card at bound
    change A.card ≤ 2*P.card+3
    omega

end Erdos132.CircumcenterConcentration
#print axioms Erdos132.CircumcenterConcentration.one_pin
#print axioms Erdos132.CircumcenterConcentration.one_rare
