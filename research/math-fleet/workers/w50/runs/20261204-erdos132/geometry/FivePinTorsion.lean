import SmallAngleDifference

namespace Erdos132.SmallAngleDifference

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Five pins with at most seven directed differences lie in one translate
of the m-torsion, for a single m between five and seven. -/
theorem five_pins_torsion {A : Finset G} (five : A.card = 5)
    (few : (differences A).card ≤ 7) (a : G) (ha : a ∈ A) :
    ∃ m : ℕ, 5 ≤ m ∧ m ≤ 7 ∧ ∀ x ∈ A, m • (x-a) = 0 := by
  classical
  let D := differences A
  have small : 2*D.card < 3*A.card := by dsimp [D]; omega
  have lower : 5 ≤ D.card := by
    have inc : A.image (fun x => x-a) ⊆ D := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact mem_differences.mpr ⟨z,hz,a,ha,rfl⟩
    have n := Finset.card_le_card inc
    rwa [Finset.card_image_of_injective _ (fun _ _ h => sub_right_cancel h),five] at n
  refine ⟨D.card,lower,few,?_⟩
  intro x hx
  let d := x-a
  have hd : d ∈ D := mem_differences.mpr ⟨x,hx,a,ha,rfl⟩
  have inc : D.image (fun z => z-d) ⊆ D := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact sub_mem_of_small_difference small hz hd
  have eqD : D.image (fun z => z-d) = D := by
    apply Finset.eq_of_subset_of_card_le inc
    rw [Finset.card_image_of_injective _ (fun _ _ h => sub_right_cancel h)]
  have sums : (∑ z ∈ D, z-d) = ∑ z ∈ D, z := by
    calc
      (∑ z ∈ D, z-d) = ∑ y ∈ D.image (fun z => z-d), y := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ e => sub_right_cancel e
      _ = ∑ z ∈ D, z := by rw [eqD]
  rw [Finset.sum_sub_distrib, Finset.sum_const] at sums
  change D.card • d = 0
  exact sub_eq_self.mp sums

#print axioms five_pins_torsion
end Erdos132.SmallAngleDifference
