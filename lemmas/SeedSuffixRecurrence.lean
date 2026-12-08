import Std

/-!
# Finite recurrence for positive suffixes in the repeated-53 case

The retained coefficient in a suffix of length `r` is `52 * 2057^r`.
The largest affordable loss is tested using integer powers. The marked zero
row bounds the number of positive rows, allowing the remaining recurrence
to be checked on finite intervals in the kernel.
-/

namespace SeedSuffixRecurrence

private def affordableLoss (budget : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if 53 ^ (k + 2) ≤ budget then k + 1 else affordableLoss budget k

/-- The largest loss with `53^(loss + 1) ≤ 52*2057^r` for a positive suffix.
Searching through `2*r` suffices because `2057 < 53^2`. -/
def loss (r : Nat) : Nat := affordableLoss (52 * 2057 ^ r) (2 * r)

private theorem affordableLoss_le {budget : Nat} (h : 53 ≤ budget) (limit : Nat) :
    53 ^ (affordableLoss budget limit + 1) ≤ budget := by
  induction limit with
  | zero => simpa [affordableLoss] using h
  | succ k ih =>
    simp only [affordableLoss]
    split
    next hle => exact hle
    next _ => exact ih

theorem loss_le {r : Nat} (hr : 0 < r) : 53 ^ (loss r + 1) ≤ 52 * 2057 ^ r := by
  apply affordableLoss_le
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2057) (show 1 ≤ r from hr)
  exact Nat.le_trans (by decide : 53 ≤ 52 * 2057 ^ 1) (Nat.mul_le_mul_left 52 hpow)

/-- Consume the smallest remaining positive exponent, starting with `t`
positive rows and the initial upper bound `U`. -/
def run : Nat → Nat → Nat
  | 0, U => U
  | r + 1, U => run r (2 * U - loss (r + 1))

theorem run_mono (t : Nat) {u v : Nat} (huv : u ≤ v) : run t u ≤ run t v := by
  induction t generalizing u v with
  | zero => exact huv
  | succ r ih =>
    exact ih (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 huv) _)

private theorem exclude {P m t D cap cutoff : Nat}
    (hrun : m ≤ run t D) (hbudget : 2 * P * 2057 ^ t ≤ 53 ^ D + 1)
    (hcut : 53 ^ cap + 1 < 2 * P * 2057 ^ cutoff)
    (hsmall : ∀ i : Fin cutoff, run i.val cap < m) : cap < D := by
  by_cases h : cap < D
  · exact h
  · have hD : D ≤ cap := by omega
    have powerD := Nat.pow_le_pow_right (by decide : 0 < 53) hD
    have ht : t < cutoff := by
      by_cases hlt : t < cutoff
      · exact hlt
      · have term := Nat.mul_le_mul_left (2 * P)
            (Nat.pow_le_pow_right (by decide : 0 < 2057) (show cutoff ≤ t by omega))
        omega
    have upper := run_mono t hD
    have impossible := hsmall ⟨t, ht⟩
    change run t cap < m at impossible
    omega

/-- Deficits from the marked row with lower bound 34359738370. -/
theorem bounds {m t D : Nat} (hm : m = 262144 ∨ m = 786432)
    (hrun : m ≤ run t D) (hbudget : 2 * 34359738370 * 2057 ^ t ≤ 53 ^ D + 1) :
    (m = 262144 → 36 ≤ D) ∧ (m = 786432 → 39 ≤ D) := by
  rcases hm with rfl | rfl
  · have h := exclude (cap := 35) (cutoff := 15) hrun hbudget (by decide +kernel)
        (by decide +kernel)
    exact ⟨fun _ => h, by omega⟩
  · have h := exclude (cap := 38) (cutoff := 17) hrun hbudget (by decide +kernel)
        (by decide +kernel)
    exact ⟨by omega, fun _ => h⟩

/-- Conditional bounds when the distinguished row has the stronger
prime-progression lower bound 786432000000002. -/
theorem bounds_large {m t D : Nat} (hm : m = 262144 ∨ m = 786432)
    (hrun : m ≤ run t D) (hbudget : 2 * 786432000000002 * 2057 ^ t ≤ 53 ^ D + 1) :
    (m = 262144 → 38 ≤ D) ∧ (m = 786432 → 41 ≤ D) := by
  rcases hm with rfl | rfl
  · have h := exclude (cap := 37) (cutoff := 15) hrun hbudget (by decide +kernel)
        (by decide +kernel)
    exact ⟨fun _ => h, by omega⟩
  · have h := exclude (cap := 40) (cutoff := 17) hrun hbudget (by decide +kernel)
        (by decide +kernel)
    exact ⟨by omega, fun _ => h⟩

/-- Even deficits strengthen the two triple-sector bounds by one. -/
theorem triple_even {t D : Nat} (heven : D % 2 = 0) (hrun : 786432 ≤ run t D) :
    (2 * 34359738370 * 2057 ^ t ≤ 53 ^ D + 1 → 40 ≤ D) ∧
    (2 * 786432000000002 * 2057 ^ t ≤ 53 ^ D + 1 → 42 ≤ D) := by
  constructor
  · intro hbudget
    have h := (bounds (Or.inr rfl) hrun hbudget).2 rfl
    omega
  · intro hbudget
    have h := (bounds_large (Or.inr rfl) hrun hbudget).2 rfl
    omega

end SeedSuffixRecurrence
