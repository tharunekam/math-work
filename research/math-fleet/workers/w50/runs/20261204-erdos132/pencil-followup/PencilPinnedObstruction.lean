import PencilLongObstruction

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- Globally frequent lengths occurring on at least one edge at the given site. -/
noncomputable def pinnedFrequent (A : Finset Plane) (o : Plane) : Finset ℝ :=
  (A.image (dist o)).filter fun d=>A.card<pairMultiplicity A d

noncomputable def pinnedLong (A : Finset Plane) (o : Plane) (D : ℝ) : Finset ℝ :=
  (pinnedFrequent A o).filter fun d=>D/2<d

private theorem use_palette {A : Finset Plane} {a b : Plane} {T : Finset ℝ} {m : ℕ}
    (size : 3≤A.card) (ha : a∈A) (hb : b∈A) (bound : ∀p∈A,∀q∈A,dist p q≤dist a b)
    (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T) (cap : T.card≤m) :
    A.card≤1+12*(4*((rareDistances A).card+2)+1)*m*((rareDistances A).card+3) := by
  have left (z : Plane) (hz:z∈A) : dist b z≤dist a b := bound b hb z hz
  have right (z : Plane) (hz:z∈A) : dist a z≤dist b a := (bound a ha z hz).trans_eq (dist_comm a b)
  exact (three_rank_budget size left right cover).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)) 1)

/-- Each diameter endpoint separately pins linearly many globally frequent
lengths if the total number of rare distances is bounded. -/
theorem endpoint_pins_frequent (A : Finset Plane) (a b : Plane) (ha : a∈A) (hb : b∈A)
    (size : 3≤A.card) (diam : ∀p∈A,∀q∈A,dist p q≤dist a b) :
    A.card≤1+12*(4*((rareDistances A).card+2)+1)*
      ((rareDistances A).card+(pinnedFrequent A a).card+1)*((rareDistances A).card+3) := by
  classical
  let T := insert 0 (rareDistances A ∪ pinnedFrequent A a)
  apply use_palette (T:=T) size ha hb diam
  · intro z hz
    apply Or.inl
    by_cases az : a=z
    · subst z
      simp [T]
    · apply mem_insert_of_mem
      by_cases frequent : A.card<pairMultiplicity A (dist a z)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hz,frequent⟩)
      · have d := length_mem ha hz az
        exact mem_union_left _ (mem_filter.mpr
          ⟨d,OMA.R_erdos_132_R3_H2_R1.positive_mult d,le_of_not_gt frequent⟩)
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)

/-- The frequent long labels in the obstruction are all seen at one of the
two given diameter endpoints. -/
theorem diameter_pins_long (A : Finset Plane) (a b : Plane) (ha : a∈A) (hb : b∈A)
    (size : 3≤A.card) (diam : ∀p∈A,∀q∈A,dist p q≤dist a b) :
    A.card≤1+12*(4*((rareDistances A).card+2)+1)*
      ((rareDistances A).card+(pinnedLong A a (dist a b) ∪ pinnedLong A b (dist a b)).card+1)*
        ((rareDistances A).card+3) := by
  classical
  let D := dist a b
  let H := pinnedLong A a D ∪ pinnedLong A b D
  let T := insert (D/2) (rareDistances A ∪ H)
  have hit {o z : Plane} (hpin : o=a ∨ o=b) (oz : o∈A) (zin : z∈A)
      (long : D/2≤dist o z) : dist o z∈T := by
    rcases eq_or_lt_of_le long with eq|lt
    · exact mem_insert.mpr (Or.inl eq.symm)
    · apply mem_insert_of_mem
      by_cases freq : A.card<pairMultiplicity A (dist o z)
      · have f : dist o z∈pinnedLong A o D :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ zin,freq⟩,lt⟩
        apply mem_union_right
        rcases hpin with rfl|rfl
        · exact mem_union_left _ f
        · exact mem_union_right _ f
      · have dp : 0≤D := dist_nonneg
        have dpos : 0<dist o z := by linarith
        have present := length_mem oz zin (dist_pos.mp dpos)
        exact mem_union_left _ (mem_filter.mpr
          ⟨present,OMA.R_erdos_132_R3_H2_R1.positive_mult present,le_of_not_gt freq⟩)
  apply use_palette (T:=T) size ha hb diam
  · intro z hz
    by_cases long : D/2≤dist a z
    · exact Or.inl (hit (Or.inl rfl) ha hz long)
    · apply Or.inr (hit (Or.inr rfl) hb hz ?_)
      have tri := dist_triangle a z b
      rw [dist_comm z b] at tri
      change dist a b/2 ≤ dist b z
      change ¬(dist a b/2≤dist a z) at long
      linarith
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.endpoint_pins_frequent
#print axioms PinnedPencils.Linear.diameter_pins_long
