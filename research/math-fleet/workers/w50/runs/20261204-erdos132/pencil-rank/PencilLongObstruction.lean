import PencilRankBudget

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- In any finite planar configuration, bounded rare-distance count forces
linearly many frequent distances strictly above half the diameter. -/
theorem frequent_long_linear_obstruction (A : Finset Plane) (a b : Plane)
    (ha : a∈A) (hb : b∈A) (size : 3≤A.card)
    (diam : ∀p∈A,∀q∈A,dist p q≤dist a b) :
    A.card ≤ 1+12*(4*((rareDistances A).card+2)+1)*
      ((rareDistances A).card+(frequentLong A (dist a b)).card+1)*((rareDistances A).card+3) := by
  classical
  let D := dist a b
  let H := frequentLong A D
  let R := (rareDistances A).card
  let M := R+H.card+1
  let T := insert (D/2) (rareDistances A ∪ H)
  let k := T.card
  have kM : k≤M := by
    have x := card_insert_le (D/2) (rareDistances A ∪ H)
    have y := card_union_le (rareDistances A) H
    change (insert (D/2) (rareDistances A ∪ H)).card ≤ (rareDistances A).card+H.card+1
    omega
  have inT (u v : Plane) (hu : u∈A) (hv : v∈A) (long : D/2 ≤ dist u v) :
      dist u v∈T := by
    rcases eq_or_lt_of_le long with eq|lt
    · exact mem_insert.mpr (Or.inl eq.symm)
    · have ld : 0≤D := dist_nonneg
      have pos : 0<dist u v := by linarith
      have label := length_mem hu hv (dist_pos.mp pos)
      apply mem_insert_of_mem
      by_cases freq : A.card < pairMultiplicity A (dist u v)
      · exact mem_union_right _ (mem_filter.mpr ⟨label,lt,freq⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨label,
          OMA.R_erdos_132_R3_H2_R1.positive_mult label,le_of_not_gt freq⟩)
  have cover (z : Plane) (hz : z∈A) : dist a z∈T ∨ dist b z∈T := by
    by_cases h : D/2 ≤ dist a z
    · exact Or.inl (inT a z ha hz h)
    · apply Or.inr (inT b z hb hz ?_)
      have tri := dist_triangle a z b
      rw [dist_comm z b] at tri
      change dist a b / 2 ≤ dist b z
      change ¬(dist a b / 2 ≤ dist a z) at h
      linarith
  have la (z : Plane) (hz:z∈A) : dist b z≤dist a b := diam b hb z hz
  have lb (z : Plane) (hz:z∈A) : dist a z≤dist b a := (diam a ha z hz).trans_eq (dist_comm a b)
  have cap := three_rank_budget size la lb cover
  change A.card ≤ 1+12*(4*(R+2)+1)*k*(R+3) at cap
  change A.card ≤ 1+12*(4*(R+2)+1)*M*(R+3)
  exact cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ kM)) 1)

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.frequent_long_linear_obstruction
