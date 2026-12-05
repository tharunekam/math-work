import DistanceFieldGenerators
import CircumcenterTranscendence

namespace Erdos132.DistanceSpectrumDimension

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.CircumcenterTranscendence (dimension)
open Erdos132.PopularCircumcenters (popular centers)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem rank_le_spectrum (A : Finset Plane) : dimension A ≤ (spectrum A).card+6 := by
  obtain ⟨S,small,same⟩ := DistanceFieldGenerators.scalar_generators A
  have rank : dimension A ≤ S.card := by
    unfold dimension
    rw [same]
    simpa only [Cardinal.toNat_natCast] using
      Cardinal.toNat_le_toNat (CircumcenterTranscendence.finite_generators S) (by simp)
  exact rank.trans small

/-- Heavy radii consume more than two directed incidences per site on average.
Their cardinality can never exceed half the total number of other sites. -/
theorem twice_popular (A : Finset Plane) : 2*(popular A).card ≤ A.card-1 := by
  let k := (centers A (popular A)).card
  have h := PopularCircumcenters.popular_incidence A (popular A) (fun _ h => h)
  change 2*(k+1)*(popular A).card ≤ k*(A.card-1) at h
  by_contra! more
  have bound := Nat.mul_le_mul_left k (Nat.le_of_lt more)
  nlinarith only [h,bound,more]

/-- For every finite point set with at least one site, the number of rare
distances controls the excess of twice its coordinate-field transcendence
degree over its number of sites. -/
theorem dimension_bound (A : Finset Plane) (nonempty : A.Nonempty) :
    2*dimension A ≤ A.card+2*(rareDistances A).card+11 := by
  have pop := twice_popular A
  have rank := rank_le_spectrum A
  have partition := card_sdiff_add_card_eq_card
    (show rareDistances A ⊆ spectrum A from filter_subset _ _)
  change (popular A).card+(rareDistances A).card=(spectrum A).card at partition
  have pos := card_pos.mpr nonempty
  omega

theorem two_rare (A : Finset Plane) (nonempty : A.Nonempty)
    (high : A.card+13 < 2*dimension A) : 2 ≤ (rareDistances A).card := by
  have h := dimension_bound A nonempty
  omega

theorem many (m : ℕ) (A : Finset Plane) (nonempty : A.Nonempty)
    (high : A.card+2*m+11 ≤ 2*dimension A) : m ≤ (rareDistances A).card := by
  have h := dimension_bound A nonempty
  omega

end Erdos132.DistanceSpectrumDimension
#print axioms Erdos132.DistanceSpectrumDimension.rank_le_spectrum
#print axioms Erdos132.DistanceSpectrumDimension.twice_popular
#print axioms Erdos132.DistanceSpectrumDimension.dimension_bound
#print axioms Erdos132.DistanceSpectrumDimension.two_rare
#print axioms Erdos132.DistanceSpectrumDimension.many
