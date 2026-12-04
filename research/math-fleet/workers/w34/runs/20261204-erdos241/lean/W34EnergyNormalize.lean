import W34Energy

open scoped BigOperators

namespace W34EnergyNormalize

open W34Signed W34R4Interval W34Energy

theorem differenceMultiplicity_zero (A : Finset ℕ) :
    differenceMultiplicity A 0 = A.card := by
  have hEq :
      ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = 0)) =
        A.diag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
    constructor
    · rintro ⟨⟨hp₁, hp₂⟩, hval⟩
      exact ⟨hp₁, by omega⟩
    · rintro ⟨hp₁, heq⟩
      exact ⟨⟨hp₁, heq ▸ hp₁⟩, by omega⟩
  change ((A ×ˢ A).filter
    (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = 0)).card = A.card
  rw [hEq, Finset.diag_card]

theorem differenceMultiplicity_of_mem_nonzero
    {A : Finset ℕ} (hB3 : IsB3 A) {d : ℤ}
    (hd : d ∈ W34Difference.differenceSet A) (hd0 : d ≠ 0) :
    differenceMultiplicity A d = 1 := by
  rcases W34Difference.mem_differenceSet.mp hd with ⟨a, ha, b, hb, hval⟩
  have hab : a ≠ b := by
    intro heq
    apply hd0
    omega
  have hEq :
      ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = d)) =
        {(b, a)} := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hpval⟩
      rcases Finset.mem_product.mp hpA with ⟨hp₁, hp₂⟩
      have hsum : a + p.1 = p.2 + b := by omega
      have hpair := W34Difference.pair_sum_unique hB3 ha hp₁ hp₂ hb hsum
      rcases pair_eq_cases hpair with ⟨ha₂, h₁b⟩ | ⟨hab', hpdiag⟩
      · exact Finset.mem_singleton.mpr (Prod.ext h₁b ha₂.symm)
      · exact (hab hab').elim
    · intro hp
      rcases Finset.mem_singleton.mp hp with rfl
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hval⟩
  change ((A ×ˢ A).filter
    (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = d)).card = 1
  rw [hEq, Finset.card_singleton]

theorem card_differenceSet_add_card
    {A : Finset ℕ} (hB3 : IsB3 A) (hA : A.Nonempty) :
    (W34Difference.differenceSet A).card + A.card = A.card ^ 2 + 1 := by
  obtain ⟨a, ha⟩ := hA
  have hzero : (0 : ℤ) ∈ W34Difference.differenceSet A :=
    W34Difference.mem_differenceSet.mpr ⟨a, ha, a, ha, by omega⟩
  have hmass :
      (∑ d ∈ W34Difference.differenceSet A, differenceMultiplicity A d) =
        A.card * A.card := by
    simpa using (sum_pairs_eq_sum_differences A (fun _ : ℤ => 1)).symm
  have hRest :
      (∑ d ∈ (W34Difference.differenceSet A).erase 0, differenceMultiplicity A d) =
        ((W34Difference.differenceSet A).erase 0).card := by
    calc
      _ = ((W34Difference.differenceSet A).erase 0).card * 1 := by
        apply Finset.sum_const_nat
        intro d hd
        rcases Finset.mem_erase.mp hd with ⟨hd0, hdD⟩
        exact differenceMultiplicity_of_mem_nonzero hB3 hdD hd0
      _ = _ := Nat.mul_one _
  have hs := Finset.sum_erase_add
    (W34Difference.differenceSet A) (differenceMultiplicity A) hzero
  have hc := Finset.card_erase_add_one hzero
  rw [hRest, differenceMultiplicity_zero, hmass] at hs
  simp only [pow_two]
  omega

theorem energy6_eq_erased_sum
    {A : Finset ℕ} (hB3 : IsB3 A) (s : ℤ) :
    energy6 A s = A.card * r4 A s +
      ∑ d ∈ (W34Difference.differenceSet A).erase 0, r4 A (d + s) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hzero : (0 : ℤ) ∈ W34Difference.differenceSet A :=
      W34Difference.mem_differenceSet.mpr ⟨a, ha, a, ha, by omega⟩
    have hRest :
        (∑ d ∈ (W34Difference.differenceSet A).erase 0,
          differenceMultiplicity A d * r4 A (d + s)) =
        ∑ d ∈ (W34Difference.differenceSet A).erase 0, r4 A (d + s) := by
      apply Finset.sum_congr rfl
      intro d hd
      rcases Finset.mem_erase.mp hd with ⟨hd0, hdD⟩
      rw [differenceMultiplicity_of_mem_nonzero hB3 hdD hd0, one_mul]
    have hs := Finset.sum_erase_add (W34Difference.differenceSet A)
      (fun d : ℤ => differenceMultiplicity A d * r4 A (d + s)) hzero
    rw [hRest, differenceMultiplicity_zero, zero_add] at hs
    rw [energy6_eq_weighted_r4]
    omega
  · have hEmpty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [energy6_eq_sum_pairs]
    simp [hEmpty, W34Difference.differenceSet]

end W34EnergyNormalize
