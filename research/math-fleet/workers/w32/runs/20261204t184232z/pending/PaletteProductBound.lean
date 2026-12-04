/-
Append after the nonempty palette extension in namespace Fleet661.
This candidate has not been compiled; the root agent owns verification.
No theorem about real Euclidean cross-distances is asserted here.
-/

namespace Fleet661

section PrimePaletteProductBound

variable {p : ℕ} [Fact p.Prime]

/-- A proper nonempty palette controls the product of the two cardinalities. -/
theorem prime_palette_card_mul_bound_nonempty
    (A B : Finset (ZMod p × ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hD : (crossProducts A B).card < p) :
    A.card * B.card ≤ (p * (crossProducts A B).card) ^ 2 := by
  classical
  have hk : 1 ≤ (crossProducts A B).card := by
    apply Finset.one_le_card.mpr
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨_, mem_crossProducts ha hb⟩
  have hsum : A.card + B.card ≤ 2 * (p * (crossProducts A B).card) := by
    calc
      A.card + B.card ≤ p * ((crossProducts A B).card + 1) :=
        prime_palette_card_bound_nonempty A B hA hB hD
      _ ≤ p * ((crossProducts A B).card + (crossProducts A B).card) :=
        Nat.mul_le_mul_left p (Nat.add_le_add_left hk _)
      _ = 2 * (p * (crossProducts A B).card) := by ring
  have hsq := Nat.mul_le_mul hsum hsum
  have hsqZ :
      ((A.card : ℤ) + (B.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) ≤
        (2 * ((p : ℤ) * ((crossProducts A B).card : ℤ))) *
          (2 * ((p : ℤ) * ((crossProducts A B).card : ℤ))) := by
    exact_mod_cast hsq
  have hprodZ :
      (A.card : ℤ) * (B.card : ℤ) ≤
        ((p : ℤ) * ((crossProducts A B).card : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
  exact_mod_cast hprodZ

/--
Every prime-field product-distance palette controls the product cardinality.
Empty sets and the full-palette case are included.
-/
theorem prime_palette_card_mul_bound
    (A B : Finset (ZMod p × ZMod p)) :
    A.card * B.card ≤ (p * (crossProducts A B).card) ^ 2 := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain hB | hB := B.eq_empty_or_nonempty
  · simp [hB]
  by_cases hD : (crossProducts A B).card < p
  · exact prime_palette_card_mul_bound_nonempty A B hA hB hD
  · have hk : p ≤ (crossProducts A B).card := Nat.le_of_not_lt hD
    have hAcap : A.card ≤ p * p := by
      simpa using Finset.card_le_card (Finset.subset_univ A)
    have hBcap : B.card ≤ p * p := by
      simpa using Finset.card_le_card (Finset.subset_univ B)
    have hcap : p * p ≤ p * (crossProducts A B).card :=
      Nat.mul_le_mul_left p hk
    simpa only [pow_two] using
      Nat.mul_le_mul (hAcap.trans hcap) (hBcap.trans hcap)

end PrimePaletteProductBound

end Fleet661
