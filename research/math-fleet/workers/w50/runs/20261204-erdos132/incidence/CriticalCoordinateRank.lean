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
private theorem two_rare_large (A : Finset Plane) (rank : A.card ≤ 2*dimension A) (large : 330 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  apply many 2 0 A
  · simpa using rank
  · simpa only [Nat.add_zero] using large

private def quickExcess (n : ℕ) : ℕ := n*(n-1)/2 - n^2/3

private theorem quickExcess_eq (n : ℕ) : compulsoryEdges n = quickExcess n := by
  simp only [compulsoryEdges,quickExcess,Nat.choose_two_right]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem interval : ∀ i : Fin 154,
    3*absoluteCap (176+i.val) < quickExcess (176+i.val) := by
  decide +kernel

/-- Under the half-rank hypothesis, 175 sites already force two rare
distances. At the odd boundary the integer coordinate rank is at least 88. -/
theorem two_rare (A : Finset Plane) (rank : A.card ≤ 2*dimension A) (large : 175 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  by_cases high : 330 ≤ A.card
  · exact two_rare_large A rank high
  have deficit := IndependentDistanceRank.rare_deficit A (by omega)
  rw [quickExcess_eq] at deficit
  by_contra! few
  by_cases edge : A.card = 175
  · rw [edge] at rank deficit
    have facts : absoluteCap 175 = 1676 ∧ quickExcess 175 = 5017 := by decide +kernel
    rw [facts.1,facts.2] at deficit
    omega
  · let i : Fin 154 := ⟨A.card-176,by omega⟩
    have ei : 176+i.val=A.card := by dsimp [i]; omega
    have gap := interval i
    rw [ei] at gap
    have scaled := Nat.mul_le_mul_left (absoluteCap A.card) rank
    have small := Nat.mul_le_mul_left (absoluteCap A.card) (show (rareDistances A).card ≤ 1 by omega)
    nlinarith only [gap,deficit,scaled,small]

theorem divergence (h m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N ≤ A.card → A.card ≤ 2*dimension A+2*h →
      m ≤ (rareDistances A).card :=
  ⟨36*(m+h+1)^2+6,fun A large rank => many m h A rank large⟩

end Erdos132.CriticalCoordinateRank
#print axioms Erdos132.CriticalCoordinateRank.order_bound
#print axioms Erdos132.CriticalCoordinateRank.many
#print axioms Erdos132.CriticalCoordinateRank.two_rare
#print axioms Erdos132.CriticalCoordinateRank.divergence
