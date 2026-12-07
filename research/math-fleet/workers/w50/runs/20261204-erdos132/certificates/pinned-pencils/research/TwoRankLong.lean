import TwoRankCover
import PencilPinnedObstruction

namespace PinnedPencils.Linear

open Finset OMA.S_erdos_132
open scoped Classical

noncomputable section

/-- Frequent lengths strictly exceeding half the diameter that occur as a spoke from
one of the two designated sites. -/
abbrev twoPinLongValues (A : Finset Plane) (a b : Plane) : Finset ℝ :=
  pinnedLong A a (dist a b) ∪ pinnedLong A b (dist a b)

/-- The two-rank obstruction for actual Euclidean configurations and the canonical
rare-distance statistic. The number of frequent long lengths only counts spokes at
these two specified diameter sites. -/
theorem two_rank_long_obstruction (A : Finset Plane) (a b : Plane) (ha : a∈A) (hb : b∈A)
    (diam : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b) :
    A.card ≤ 4 + 8*((rareDistances A).card+(twoPinLongValues A a b).card+1)*
      ((rareDistances A).card+2)*(4*(rareDistances A).card+3) := by
  classical
  by_cases size : 3 ≤ A.card
  · have ne : a ≠ b := by
      intro equal
      subst b
      have sub : A ⊆ {a} := by
        intro x hx
        have bound : dist x a ≤ 0 := by simpa using diam x hx a ha
        exact mem_singleton.mpr (dist_eq_zero.mp (le_antisymm bound dist_nonneg))
      have lim := card_le_card sub
      simp only [card_singleton] at lim
      omega
    let D := dist a b
    let R := (rareDistances A).card
    let H := (twoPinLongValues A a b).card
    let T := insert (D/2) (rareDistances A ∪ twoPinLongValues A a b)
    have cardT : T.card ≤ R+H+1 := by
      have ins := card_insert_le (D/2) (rareDistances A ∪ twoPinLongValues A a b)
      have un := card_union_le (rareDistances A) (twoPinLongValues A a b)
      dsimp only [T,R,H]
      omega
    have positive : 0 < D := dist_pos.mpr ne
    have mark {x z : Plane} (hx : x∈A) (hz : z∈A) (pin : x=a ∨ x=b)
        (lower : D/2 ≤ dist x z) : dist x z ∈ T := by
      by_cases eq : dist x z = D/2
      · exact mem_insert.mpr (Or.inl eq)
      · have long : D/2 < dist x z := lt_of_le_of_ne lower (Ne.symm eq)
        have dpos : 0 < dist x z := by linarith
        have active : dist x z ∈ PinnedPencils.lengths A :=
          mem_image.mpr ⟨(x,z),mem_offDiag.mpr ⟨hx,hz,dist_pos.mp dpos⟩,rfl⟩
        apply mem_insert.mpr
        apply Or.inr
        by_cases freq : A.card < pairMultiplicity A (dist x z)
        · apply mem_union_right
          rcases pin with rfl|rfl
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
              ⟨mem_image.mpr ⟨z,hz,rfl⟩,freq⟩,long⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
              ⟨mem_image.mpr ⟨z,hz,rfl⟩,freq⟩,long⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨active,
            OMA.R_erdos_132_R2.multiplicity_pos active,le_of_not_gt freq⟩)
    have cover (z : Plane) (hz : z∈A) : dist a z∈T ∨ dist b z∈T := by
      by_cases lower : D/2 ≤ dist a z
      · exact Or.inl (mark ha hz (Or.inl rfl) lower)
      · have tri := dist_triangle a z b
        rw [dist_comm z b] at tri
        have right : D/2 ≤ dist b z := by change D ≤ dist a z + dist b z at tri; linarith
        exact Or.inr (mark hb hz (Or.inr rfl) right)
    change A.card ≤ 4+8*(R+H+1)*(R+2)*(4*R+3)
    rcases two_rank_cover ha hb ne diam cover with short|long
    · calc
        A.card ≤ 2+2*(R+1)^2 := short
        _ ≤ 4+8*(R+H+1)*(R+2)*(4*R+3) := by ring_nf; omega
    · calc
        A.card ≤ 4+8*T.card*(R+2)*(4*R+3) := long
        _ ≤ 4+8*(R+H+1)*(R+2)*(4*R+3) := by gcongr
  · omega

/-- Using every realized length as the covering palette removes even the added midpoint
from the cardinal multiplier in the spectrum-only inequality. -/
theorem two_rank_spectrum_obstruction (A : Finset Plane) (a b : Plane) (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (diam : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b) :
    A.card ≤ 4+8*(PinnedPencils.lengths A).card*((rareDistances A).card+2)*
      (4*(rareDistances A).card+3) := by
  classical
  let L := PinnedPencils.lengths A
  let R := (rareDistances A).card
  have realized {u v : Plane} (hu : u∈A) (hv : v∈A) (diff : u≠v) : dist u v ∈ L :=
    mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,diff⟩,rfl⟩
  have positive : 1 ≤ L.card := Finset.card_pos.mpr ⟨dist a b,realized ha hb ne⟩
  have cover (z : Plane) (hz : z∈A) : dist a z∈L ∨ dist b z∈L := by
    by_cases same : z=a
    · subst z
      exact Or.inr (realized hb ha ne.symm)
    · exact Or.inl (realized ha hz (Ne.symm same))
  rcases two_rank_cover ha hb ne diam cover with short|long
  · calc A.card ≤ 2+2*(R+1)^2 := short
         _ ≤ 4+8*1*(R+2)*(4*R+3) := by ring_nf; omega
         _ ≤ 4+8*L.card*(R+2)*(4*R+3) := by gcongr
  · exact long

end
end PinnedPencils.Linear

#print axioms PinnedPencils.Linear.two_rank_long_obstruction
#print axioms PinnedPencils.Linear.two_rank_spectrum_obstruction
