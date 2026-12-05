import WindowBound90
import SmallAnchor26
import Dual32

namespace FourTermInterval.Mixed38

/-- The three orderings of lengths 26, 32, and 32 must all attain every
block cap when a progression-free selection has at least 51 points. -/
theorem upper50_of_incompatible
    (incompatible : ∀ t, Free t 38 → 18 ≤ count t 0 32 → 15 ≤ count t 6 26 →
      18 ≤ count t 6 32 → False) {s : Nat → Bool} (hf : Free s 90) :
    count s 0 90 ≤ 50 := by
  apply Nat.le_of_not_lt
  intro above
  have cap32 (j : Nat) (inside : j+32 ≤ 90) : count s j 32 ≤ 18 := by
    have h := AffineCover.Dual32.upperBound (free_translate hf inside)
    simpa only [count_translate, Nat.add_zero] using h
  have cap26 (j : Nat) (inside : j+26 ≤ 90) : count s j 26 ≤ 15 := by
    have h := SmallBank.Certified26.upper26 (free_translate hf inside)
    simpa only [count_translate, Nat.add_zero] using h
  have A : count s 0 90 = count s 0 26 + count s 26 32 + count s 58 32 := by
    have first : count s 0 90 = count s 0 58 + count s 58 32 := count_append s 0 58 32
    have second : count s 0 58 = count s 0 26 + count s 26 32 := count_append s 0 26 32
    omega
  have B : count s 0 90 = count s 0 32 + count s 32 26 + count s 58 32 := by
    have first : count s 0 90 = count s 0 58 + count s 58 32 := count_append s 0 58 32
    have second : count s 0 58 = count s 0 32 + count s 32 26 := count_append s 0 32 26
    omega
  have C : count s 0 90 = count s 0 32 + count s 32 32 + count s 64 26 := by
    have first : count s 0 90 = count s 0 64 + count s 64 26 := count_append s 0 64 26
    have second : count s 0 64 = count s 0 32 + count s 32 32 := count_append s 0 32 32
    omega
  have start26 := cap26 0 (by decide)
  have start32 := cap32 0 (by decide)
  have end32 := cap32 58 (by decide)
  have end26 := cap26 64 (by decide)
  apply incompatible (fun j => s (26+j)) (free_translate hf (by decide : 26+38 ≤ 90))
  · change 18 ≤ count (fun j => s (26+j)) 0 32
    rw [count_translate]
    change 18 ≤ count s 26 32
    omega
  · rw [count_translate]
    change 15 ≤ count s 32 26
    omega
  · rw [count_translate]
    change 18 ≤ count s 32 32
    omega

#print axioms upper50_of_incompatible

end FourTermInterval.Mixed38
