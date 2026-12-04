import W34R4Difference

open scoped BigOperators

namespace W34Energy

open W34Signed W34R4Interval W34R4Difference

/-- Six ordered coordinates, stored as the pair (c,f) and the quadruple ((a,b),(d,e)). -/
abbrev Six := Σ _ : ℕ × ℕ, Quad

/-- The ordered solutions of a+b+c-d-e-f=s, including repeated coordinates. -/
def sixFiber (A : Finset ℕ) (s : ℤ) : Finset Six :=
  (A ×ˢ A).sigma (fun p : ℕ × ℕ =>
    quadFiber A (((p.2 : ℤ) - (p.1 : ℤ)) + s))

def energy6 (A : Finset ℕ) (s : ℤ) : ℕ :=
  (sixFiber A s).card

theorem mem_sixFiber {A : Finset ℕ} {s : ℤ} {p : Six} :
    p ∈ sixFiber A s ↔
      p.1.1 ∈ A ∧ p.1.2 ∈ A ∧
      p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A ∧ p.2.2.1 ∈ A ∧ p.2.2.2 ∈ A ∧
      (p.2.1.1 : ℤ) + (p.2.1.2 : ℤ) + (p.1.1 : ℤ) -
        (p.2.2.1 : ℤ) - (p.2.2.2 : ℤ) - (p.1.2 : ℤ) = s := by
  simp only [sixFiber, Finset.mem_sigma, Finset.mem_product, mem_quadFiber]
  constructor
  · rintro ⟨⟨hc, hf⟩, ha, hb, hd, he, hval⟩
    exact ⟨hc, hf, ha, hb, hd, he, by omega⟩
  · rintro ⟨hc, hf, ha, hb, hd, he, hval⟩
    exact ⟨⟨hc, hf⟩, ha, hb, hd, he, by omega⟩

theorem energy6_eq_sum_pairs (A : Finset ℕ) (s : ℤ) :
    energy6 A s =
      ∑ p ∈ A ×ˢ A, r4 A (((p.2 : ℤ) - (p.1 : ℤ)) + s) := by
  simp only [energy6, sixFiber, Finset.card_sigma, r4]

/-- The number of ordered pairs with prescribed second-minus-first difference. -/
def differenceMultiplicity (A : Finset ℕ) (d : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = d)).card

theorem sum_pairs_eq_sum_differences (A : Finset ℕ) (f : ℤ → ℕ) :
    (∑ p ∈ A ×ˢ A, f ((p.2 : ℤ) - (p.1 : ℤ))) =
      ∑ d ∈ W34Difference.differenceSet A, differenceMultiplicity A d * f d := by
  have hmap :
      ∀ p ∈ A ×ˢ A, (p.2 : ℤ) - (p.1 : ℤ) ∈ W34Difference.differenceSet A := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    exact W34Difference.mem_differenceSet.mpr ⟨p.2, hp₂, p.1, hp₁, rfl⟩
  calc
    _ = ∑ d ∈ W34Difference.differenceSet A,
        ∑ p ∈ A ×ˢ A with (p.2 : ℤ) - (p.1 : ℤ) = d, f d :=
      (Finset.sum_fiberwise_of_maps_to'
        (s := A ×ˢ A) (t := W34Difference.differenceSet A)
        (g := fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ)) hmap f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      change (∑ p ∈ (A ×ˢ A).filter
        (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = d), f d) =
        ((A ×ˢ A).filter
          (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = d)).card * f d
      apply Finset.sum_const_nat
      intro p hp
      rfl

theorem energy6_eq_weighted_r4 (A : Finset ℕ) (s : ℤ) :
    energy6 A s = ∑ d ∈ W34Difference.differenceSet A,
      differenceMultiplicity A d * r4 A (d + s) := by
  rw [energy6_eq_sum_pairs]
  exact sum_pairs_eq_sum_differences A (fun d : ℤ => r4 A (d + s))

theorem energy6_zero_decomposition
    {A : Finset ℕ} (hB3 : IsB3 A) :
    energy6 A 0 =
      A.card * (2 * A.card ^ 2 - A.card) +
        (A.card * A.card - A.card) * (4 * A.card - 4) := by
  have hDiag :
      (∑ p ∈ A.diag, r4 A ((p.2 : ℤ) - (p.1 : ℤ))) =
        A.card * (2 * A.card ^ 2 - A.card) := by
    calc
      _ = A.diag.card * (2 * A.card ^ 2 - A.card) := by
        apply Finset.sum_const_nat
        intro p hp
        have heq := (Finset.mem_diag.mp hp).2
        have hz : (p.2 : ℤ) - (p.1 : ℤ) = 0 := by omega
        rw [hz, r4_zero hB3]
      _ = _ := by rw [Finset.diag_card]
  have hOff :
      (∑ p ∈ A.offDiag, r4 A ((p.2 : ℤ) - (p.1 : ℤ))) =
        (A.card * A.card - A.card) * (4 * A.card - 4) := by
    calc
      _ = A.offDiag.card * (4 * A.card - 4) := by
        apply Finset.sum_const_nat
        intro p hp
        rcases Finset.mem_offDiag.mp hp with ⟨hp₁, hp₂, hne⟩
        exact r4_at_nonzero_difference hB3 hp₂ hp₁ (Ne.symm hne)
      _ = _ := by rw [Finset.offDiag_card]
  rw [energy6_eq_sum_pairs]
  simp only [add_zero]
  rw [← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag A), hDiag, hOff]

theorem energy_polynomial (m : ℕ) :
    m * (2 * m ^ 2 - m) + (m * m - m) * (4 * m - 4) + 9 * m ^ 2 =
      6 * m ^ 3 + 4 * m := by
  cases m with
  | zero => norm_num
  | succ n =>
    change (n + 1) * (2 * (n + 1) ^ 2 - (n + 1)) +
      ((n + 1) * (n + 1) - (n + 1)) * (4 * (n + 1) - 4) +
        9 * (n + 1) ^ 2 = 6 * (n + 1) ^ 3 + 4 * (n + 1)
    have hE4 : 2 * (n + 1) ^ 2 - (n + 1) = 2 * n ^ 2 + 3 * n + 1 := by
      have h : 2 * (n + 1) ^ 2 = (2 * n ^ 2 + 3 * n + 1) + (n + 1) := by ring
      omega
    have hOff : (n + 1) * (n + 1) - (n + 1) = n ^ 2 + n := by
      have h : (n + 1) * (n + 1) = (n ^ 2 + n) + (n + 1) := by ring
      omega
    have hD : 4 * (n + 1) - 4 = 4 * n := by omega
    rw [hE4, hOff, hD]
    ring

/-- The subtraction-free sixth-energy identity, valid also for empty and singleton sets. -/
theorem energy6_zero_identity
    {A : Finset ℕ} (hB3 : IsB3 A) :
    energy6 A 0 + 9 * A.card ^ 2 = 6 * A.card ^ 3 + 4 * A.card := by
  rw [energy6_zero_decomposition hB3]
  exact energy_polynomial A.card

theorem energy6_zero
    {A : Finset ℕ} (hB3 : IsB3 A) :
    energy6 A 0 = 6 * A.card ^ 3 + 4 * A.card - 9 * A.card ^ 2 := by
  have h := energy6_zero_identity hB3
  omega

end W34Energy
