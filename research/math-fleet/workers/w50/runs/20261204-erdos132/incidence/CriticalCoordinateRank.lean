import CriticalRankArithmetic
import IndependentDistanceRank
import SingleDistanceCube

namespace Erdos132.CriticalCoordinateRank

open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.CircumcenterTranscendence (dimension)
open Erdos132.IndependentDistanceRank (compulsoryEdges)
open Erdos132.SingleDistanceCodegrees (absoluteCap)
open OMA.S_erdos_132 (rareDistances)

/-- Allow h missing pairs of independent coordinates below the critical
threshold n/2. At fixed h and R the size of the configuration is bounded. -/
theorem order_bound (A : Finset Plane) (h : ℕ) (two : 2 ≤ A.card)
    (rank : A.card ≤ 2*dimension A+2*h) :
    A.card ≤ 36*((rareDistances A).card+h+2)^2+5 := by
  have deficit := IndependentDistanceRank.rare_deficit A two
  have scaled := Nat.mul_le_mul_left (absoluteCap A.card) rank
  have budget : compulsoryEdges A.card ≤ absoluteCap A.card*((rareDistances A).card+h+2) := by
    nlinarith only [deficit,scaled]
  exact CriticalRankArithmetic.order_bound A.card (absoluteCap A.card) ((rareDistances A).card+h)
    (SingleDistanceCodegrees.absoluteCap_sq_le_cube A.card) budget

/-- Every high-rank family satisfies the quantitative divergence assertion
with an explicit threshold independent of the coordinates. -/
theorem many (m h : ℕ) (A : Finset Plane) (rank : A.card ≤ 2*dimension A+2*h)
    (large : 36*(m+h+1)^2+6 ≤ A.card) : m ≤ (rareDistances A).card := by
  have result := order_bound A h (by omega) rank
  by_contra! fewer
  have sum : (rareDistances A).card+h+2 ≤ m+h+1 := by omega
  have sq := Nat.pow_le_pow_left sum 2
  omega

/-- At and above half the number of sites in coordinate transcendence
degree, 330 sites suffice for the first canonical rare-distance assertion. -/
theorem two_rare (A : Finset Plane) (rank : A.card ≤ 2*dimension A) (large : 330 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  apply many 2 0 A
  · simpa using rank
  · simpa only [Nat.add_zero] using large

theorem divergence (h m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N ≤ A.card → A.card ≤ 2*dimension A+2*h →
      m ≤ (rareDistances A).card :=
  ⟨36*(m+h+1)^2+6,fun A large rank => many m h A rank large⟩

end Erdos132.CriticalCoordinateRank
#print axioms Erdos132.CriticalCoordinateRank.order_bound
#print axioms Erdos132.CriticalCoordinateRank.many
#print axioms Erdos132.CriticalCoordinateRank.two_rare
#print axioms Erdos132.CriticalCoordinateRank.divergence
