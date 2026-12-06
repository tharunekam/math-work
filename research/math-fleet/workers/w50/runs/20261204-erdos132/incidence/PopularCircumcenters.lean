import PopularCenterBudget
import PinnedIncidences

namespace Erdos132.PopularCircumcenters

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (deg edges row column twice_multiplicity)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

noncomputable def popular (A : Finset Plane) := spectrum A \ rareDistances A

/-- These sites are centers of a circle passing through at least three other
sites at a radius from L. -/
noncomputable def centers (A : Finset Plane) (L : Finset ℝ) :=
  A.filter (fun x => ∃ d ∈ L, 2 < deg A x d)

private theorem center_subset (A : Finset Plane) (L : Finset ℝ) : centers A L ⊆ A := filter_subset _ _

private theorem ordinary {A : Finset Plane} {L : Finset ℝ} {x : Plane}
    (good : x∈A \ centers A L) {d : ℝ} (hd : d∈L) : deg A x d ≤ 2 := by
  have g := mem_sdiff.mp good
  exact le_of_not_gt (fun large => g.2 (mem_filter.mpr ⟨g.1,d,hd,large⟩))

private theorem heavy {A : Finset Plane} {d : ℝ} (hd : d∈popular A) :
    2*(A.card+1) ≤ ∑ x ∈ A, deg A x d := by
  obtain ⟨reached,outside⟩ := mem_sdiff.mp hd
  have more : A.card < pairMultiplicity A d := by
    by_contra! small
    exact outside (mem_filter.mpr ⟨reached,CollinearRare.realized_pos reached,small⟩)
  rw [column,twice_multiplicity]
  omega

private theorem rare_sub (A : Finset Plane) : rareDistances A ⊆ spectrum A := filter_subset _ _

theorem popular_incidence (A : Finset Plane) (L : Finset ℝ) (covers : popular A ⊆ L) :
    2*((centers A L).card+1)*(popular A).card ≤ (centers A L).card*(A.card-1) := by
  apply PopularCenterBudget.popular A (centers A L) (popular A) (center_subset A L) (deg A)
  · intro x hx
    have xa := center_subset A L hx
    exact (sum_le_sum_of_subset (show popular A ⊆ spectrum A from sdiff_subset)).trans (row A xa).le
  · exact fun x good d hd => ordinary good (covers hd)
  · exact fun _ hd => heavy hd

/-- At one pin with at most two neighbors of each length, the visible
spectrum accounts for all other sites, with at most two sites per color. -/
theorem all_center_bound (A : Finset Plane) (h : (A \ centers A (spectrum A)).Nonempty) :
    A.card-1 ≤ 2*((centers A (spectrum A)).card+1)*(rareDistances A).card := by
  obtain ⟨x,hx⟩ := h
  apply PopularCenterBudget.with_ordinary_pin A.card (centers A (spectrum A)).card
    (popular A).card (rareDistances A).card (popular_incidence A _ sdiff_subset)
  have spent : A.card-1 ≤ 2*(spectrum A).card := calc
    _ = ∑ d ∈ spectrum A, deg A x d := (row A (mem_sdiff.mp hx).1).symm
    _ ≤ ∑ _d ∈ spectrum A, 2 := sum_le_sum (fun d hd => ordinary hx hd)
    _ = _ := by simp [Nat.mul_comm]
  have partition := card_sdiff_add_card_eq_card (rare_sub A)
  change (popular A).card+(rareDistances A).card=(spectrum A).card at partition
  rw [partition]
  exact spent

/-- An unrestricted necessary inequality. Only circumcenters at *popular*
radii count as exceptional. Every finite planar configuration is admitted. -/
theorem popular_center_bound (A : Finset Plane) :
    let E := centers A (popular A)
    let G := A \ E
    G.card*(A.card-1) ≤ 2*A.card*(E.card+1)*(rareDistances A).card := by
  classical
  let R := rareDistances A
  let P := popular A
  let E := centers A P
  let G := A \ E
  apply PopularCenterBudget.with_rare_mass A.card E.card G.card P.card R.card
    (popular_incidence A P (fun _ h => h))
  have one (x : Plane) (hx : x∈G) : A.card-1 ≤ 2*P.card + ∑ d ∈ R, deg A x d := by
    have sum := sum_sdiff (f:=deg A x) (rare_sub A)
    change (∑ d ∈ P, deg A x d)+(∑ d ∈ R, deg A x d) = _ at sum
    rw [row A (mem_sdiff.mp hx).1] at sum
    have cap : (∑ d ∈ P, deg A x d) ≤ 2*P.card := calc
      _ ≤ ∑ _d ∈ P, 2 := sum_le_sum (fun d hd => ordinary hx hd)
      _ = _ := by simp [Nat.mul_comm]
    omega
  have cols : (∑ x ∈ G, ∑ d ∈ R, deg A x d) ≤ 2*A.card*R.card := calc
    _ = ∑ d ∈ R, ∑ x ∈ G, deg A x d := sum_comm
    _ ≤ ∑ _d ∈ R, 2*A.card := by
      apply sum_le_sum
      intro d hd
      have bound : pairMultiplicity A d ≤ A.card := (mem_filter.mp hd).2.2
      calc
        (∑ x ∈ G, deg A x d) ≤ ∑ x ∈ A, deg A x d := sum_le_sum_of_subset sdiff_subset
        _ = 2*pairMultiplicity A d := (column A d).trans (twice_multiplicity A d)
        _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = _ := by simp [Nat.mul_comm]
  calc
    _ = ∑ _x ∈ G, (A.card-1) := by simp
    _ ≤ ∑ x ∈ G, (2*P.card+∑ d ∈ R, deg A x d) := sum_le_sum one
    _ = G.card*(2*P.card)+(∑ x ∈ G, ∑ d ∈ R, deg A x d) := by rw [sum_add_distrib]; simp
    _ ≤ _ := Nat.add_le_add_left cols _

/-- In every finite planar set, its size is bounded by the number of rare
distances and the number of sites with three neighbors at a popular radius. -/
theorem size_bound (A : Finset Plane) :
    A.card ≤ (2*(rareDistances A).card+1)*((centers A (popular A)).card+1) := by
  let E := centers A (popular A)
  let G := A \ E
  have partition : G.card+E.card=A.card := card_sdiff_add_card_eq_card (center_subset A (popular A))
  have h := popular_center_bound A
  change G.card*(A.card-1) ≤ 2*A.card*(E.card+1)*(rareDistances A).card at h
  rw [←partition] at h
  have final := PopularCenterBudget.total_size G.card E.card (rareDistances A).card h
  rw [partition] at final
  exact final

theorem at_most_one (A : Finset Plane) (few : (rareDistances A).card ≤ 1) :
    A.card ≤ 3*((centers A (popular A)).card+1) :=
  (size_bound A).trans (Nat.mul_le_mul_right _ (show 2*(rareDistances A).card+1 ≤ 3 by omega))

theorem many (A : Finset Plane) (K t : ℕ) (sparse : (centers A (popular A)).card ≤ K)
    (large : (2*t+1)*(K+1) < A.card) : t < (rareDistances A).card := by
  by_contra! few
  have bound := (size_bound A).trans (Nat.mul_le_mul
    (show 2*(rareDistances A).card+1 ≤ 2*t+1 by omega) (Nat.add_le_add_right sparse 1))
  exact (not_le_of_gt large) bound

end Erdos132.PopularCircumcenters
#print axioms Erdos132.PopularCircumcenters.popular_incidence
#print axioms Erdos132.PopularCircumcenters.all_center_bound
#print axioms Erdos132.PopularCircumcenters.popular_center_bound
#print axioms Erdos132.PopularCircumcenters.size_bound
#print axioms Erdos132.PopularCircumcenters.at_most_one
#print axioms Erdos132.PopularCircumcenters.many
