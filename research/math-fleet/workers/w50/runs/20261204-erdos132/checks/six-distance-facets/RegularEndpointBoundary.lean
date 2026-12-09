import EndpointDeletions
import RegularDeletion

namespace Erdos132.EndpointDeletions

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.RegularDeletion (powerFibre)

/-- When the complete frequency sum is one plus exactly the minimum
possible contribution of the common lengths, the canonical rare length
occurs once and all common lengths have the same multiplicity. -/
theorem canonical_saturation (A : Finset Plane) (d : ℝ) (m : Nat)
    (only : rareDistances A = {d}) (levels : (spectrum A).card = m+1)
    (budget : A.card*(A.card-1) = 2*(m*(A.card+1)+1)) :
    pairMultiplicity A d = 1 ∧ ∀ e ∈ spectrum A, e ≠ d → pairMultiplicity A e = A.card+1 := by
  classical
  have rare : d ∈ rareDistances A := by rw [only]; simp
  have live : d ∈ spectrum A := (mem_filter.mp rare).1
  have pos : 0 < pairMultiplicity A d := (mem_filter.mp rare).2.1
  let H := (spectrum A).erase d
  have count : H.card = m := by simp [H,card_erase_of_mem live,levels]
  have heavy (e : ℝ) (he : e ∈ H) : A.card+1 ≤ pairMultiplicity A e := by
    obtain ⟨diff,orig⟩ := mem_erase.mp he
    by_contra! small
    have er : e ∈ rareDistances A :=
      mem_filter.mpr ⟨orig,Erdos132.CollinearRare.realized_pos orig,by omega⟩
    rw [only,mem_singleton] at er
    exact diff er
  have cost : (∑ _e ∈ H, (A.card+1)) = m*(A.card+1) := by simp [count]
  have lower := (sum_le_sum heavy)
  have partition := sum_erase_add (s := spectrum A) (f := pairMultiplicity A) live
  change (∑ e ∈ H, pairMultiplicity A e) + pairMultiplicity A d =
    (∑ e ∈ spectrum A, pairMultiplicity A e) at partition
  have total := Erdos132.ThirteenFrequency.total A
  rw [budget] at total
  have costEq : (∑ _e ∈ H, (A.card+1)) = ∑ e ∈ H, pairMultiplicity A e := by omega
  have exactEach := (sum_eq_sum_iff_of_le heavy).mp costEq
  exact ⟨by omega,fun e he ne => (exactEach e (mem_erase.mpr ⟨ne,he⟩)).symm⟩

/-- Use the standard orthonormal coordinates of the complex plane. -/
noncomputable def complexChart : Plane ↪ ℂ :=
  ⟨Complex.orthonormalBasisOneI.repr.symm,Complex.orthonormalBasisOneI.repr.symm.injective⟩

theorem complexChart_dist (p q : Plane) : dist (complexChart p) (complexChart q) = dist p q :=
  Complex.orthonormalBasisOneI.repr.symm.isometry.dist_eq p q

def regularImage (n : Nat) (A : Finset Plane) : Prop :=
  ∃ center phase : ℂ, (↑(A.map complexChart) : Set ℂ) = powerFibre n center phase

theorem no_distinct_regular_deletions (n : Nat) (hn : n ≠ 0) (A : Finset Plane)
    (five : 5 ≤ A.card) (p : Plane) (hp : p ∈ A) (q : Plane) (hq : q ∈ A) (ne : p ≠ q)
    (left : regularImage n (A.erase p)) (right : regularImage n (A.erase q)) : False := by
  classical
  obtain ⟨a,u,first⟩ := left
  obtain ⟨b,v,second⟩ := right
  rw [map_erase] at first second
  exact Erdos132.RegularDeletion.two_deletions_cannot_both_be_regular hn (A.map complexChart)
    (by simpa using five) (mem_map_of_mem complexChart hp) (mem_map_of_mem complexChart hq)
    (fun h => ne (complexChart.injective h)) first second

/-- At the saturated even-order boundary, the only geometric premise is the
classification of capped lower-order sets as regular polygons. -/
theorem no_unique_at_regular_boundary (A : Finset Plane) (m n : Nat)
    (hn : n ≠ 0) (five : 5 ≤ A.card) (levels : (spectrum A).card = m+1)
    (budget : A.card*(A.card-1) = 2*(m*(A.card+1)+1))
    (classify : ∀ v ∈ A, (spectrum (A.erase v)).card ≤ m →
      (∀ e ∈ spectrum (A.erase v), pairMultiplicity (A.erase v) e ≤ A.card+1) →
      regularImage n (A.erase v)) (d : ℝ) (only : rareDistances A = {d}) : False := by
  obtain ⟨single,freq⟩ := canonical_saturation A d m only levels budget
  exact exclude_singleton_by_deletions A d m (A.card+1) single levels.le
    (fun e he ne => (freq e he ne).le) (regularImage n) classify
    (no_distinct_regular_deletions n hn A five)

end Erdos132.EndpointDeletions

#print axioms Erdos132.EndpointDeletions.canonical_saturation
#print axioms Erdos132.EndpointDeletions.complexChart_dist
#print axioms Erdos132.EndpointDeletions.no_distinct_regular_deletions
#print axioms Erdos132.EndpointDeletions.no_unique_at_regular_boundary
