prelude
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- Divisibility by a base power is unchanged when leading blocks are
prepended to a nonzero terminal block of its specified width. -/
theorem pow_dvd_decimal_tail_iff {base c e w k : Nat} (he : 0 < e)
    (hwidth : e < base ^ w) :
    base ^ k ∣ c * base ^ w + e ↔ base ^ k ∣ e := by
  have inside (a : Nat) (ha : a ≤ w) :
      base ^ a ∣ c * base ^ w + e ↔ base ^ a ∣ e := by
    have hp : base ^ a ∣ base ^ w := by
      obtain ⟨z, hz⟩ : ∃ z, w = a + z := ⟨w - a, by omega⟩
      exact ⟨base ^ z, by rw [hz, Nat.pow_add]⟩
    have hm : base ^ a ∣ c * base ^ w := by
      exact Nat.dvd_trans hp (Nat.dvd_mul_left _ _)
    constructor
    · intro h
      have q := Nat.dvd_sub h hm
      simpa only [Nat.add_sub_cancel_left] using q
    · exact Nat.dvd_add hm
  by_cases hk : k ≤ w
  · exact inside k hk
  · have hwk : base ^ w ∣ base ^ k := by
      obtain ⟨z,hz⟩ : ∃ z, k = w + z := ⟨k-w, by omega⟩
      exact ⟨base ^ z, by rw [hz, Nat.pow_add]⟩
    have hne : ¬ base ^ w ∣ e := fun h => Nat.not_le_of_lt hwidth (Nat.le_of_dvd he h)
    constructor
    · intro h
      exact (hne ((inside w (Nat.le_refl _)).mp (Nat.dvd_trans hwk h))).elim
    · intro h
      exact (hne (Nat.dvd_trans hwk h)).elim

theorem positive_tail_ge_of_trailing_zeroes {c e w k : Nat} (he : 0 < e)
    (hwidth : e < 10 ^ w) (hzero : 10 ^ k ∣ c * 10 ^ w + e) : 10 ^ k ≤ e :=
  Nat.le_of_dvd he ((pow_dvd_decimal_tail_iff he hwidth).mp hzero)

end OeisA67599Research
