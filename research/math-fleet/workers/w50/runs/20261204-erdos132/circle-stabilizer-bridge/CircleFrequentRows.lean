import CircleMomentCanonical

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- Adding a point to a two-neighbour distance graph can produce a globally
frequent distance only when every base row is full and the new site sees
two base points. No realization or positivity hypothesis is necessary. -/
theorem full_rows_of_frequent (C : Finset Plane) {v : Plane} (absent : v∉C) (d : ℝ)
    (popular : (insert v C).card<pairMultiplicity (insert v C) d)
    (spoke : row C v d≤2) (base : ∀a∈C,row C a d≤2) :
    row C v d=2 ∧ ∀a∈C,row C a d=2 := by
  classical
  have count := ordered_eq_twice (insert v C) d
  rw [card_insert_of_notMem absent] at popular
  have occupied : 0<ordered (insert v C) d := by omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp occupied
  obtain ⟨off,eq⟩ := Finset.mem_filter.mp hq
  have positive : 0<d := eq ▸ dist_pos.mpr (Finset.mem_offDiag.mp off).2.2
  rw [insert_ordered C absent positive] at count
  have ceiling : (∑a∈C,row C a d)≤(∑_a∈C,2) := Finset.sum_le_sum base
  have total : (∑_a∈C,2)=2*C.card := by simp [Nat.mul_comm]
  have full : (∑a∈C,row C a d)=(∑_a∈C,2) := by omega
  exact ⟨by omega,(Finset.sum_eq_sum_iff_of_le base).mp full⟩

/-- Every frequent distance in the physical circle and one arbitrary
noncentral observer has full degree two at all base sites and exactly two
spokes at the observer. The statement uses canonical unordered pairs. -/
theorem full_circle_rows_of_frequent (C : Finset Plane) (o : Plane) (r : ℝ)
    (positive : 0<r) (shell : ∀a∈C,dist a o=r) (v : Plane) (absent : v∉C)
    (away : v≠o) (d : ℝ) (popular : (insert v C).card<pairMultiplicity (insert v C) d) :
    row C v d=2 ∧ ∀a∈C,row C a d=2 := by
  apply full_rows_of_frequent C absent d popular (two_on_circle C away r shell d)
  intro a ha
  exact two_on_circle C (dist_pos.mp (by rw [shell a ha]; exact positive)) r shell d

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.full_rows_of_frequent
#print axioms Erdos132.CircleRowMoments.full_circle_rows_of_frequent
