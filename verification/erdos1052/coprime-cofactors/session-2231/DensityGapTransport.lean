prelude
import Init.Data.Nat.Mod
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Dvd
import Init.Tactics
import Init.Omega

/-! Transport gaps of a Boolean indicator to the odd terms of any even-step progression. -/
namespace BinaryCofactor53

theorem transport {R : Nat → Prop} {marked : Nat → Bool}
    (gaps : ∀ a s length B : Nat, 0 < s →
      ∃ j : Nat, B < j ∧ ∀ i, i < length → marked (a+s*(j+i)) = false)
    (mark : ∀ m : Nat, R m → m % 2 = 1 → marked m = true)
    (a s length B : Nat) (hs : 0 < s) (h2 : 2 ∣ s) (ha : a % 2 = 1) :
    ∃ j : Nat, B < j ∧ ∀ i, i < length → ¬ R (a+s*(j+i)) := by
  obtain ⟨j, above, avoids⟩ := gaps a s length B hs
  refine ⟨j, above, ?_⟩
  intro i hi present
  have evenTerm : 2 ∣ s*(j+i) := Nat.dvd_trans h2 (Nat.dvd_mul_right s (j+i))
  have parity : (a+s*(j+i)) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd evenTerm, Nat.add_zero, ha]
  exact Bool.noConfusion ((mark _ present parity).symm.trans (avoids i hi))

end BinaryCofactor53
