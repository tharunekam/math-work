import Mathlib

/-!
Classification of the exact two-bit prefix-extension mechanism for the
white-driven finite left half. This is not a classification of all Q01
survivors. In particular, failure of this mechanism to produce a long-lived
example says nothing about a general finite seed.
-/

namespace MathFleetW21Rule30.BoundaryResearch

/-- Bit j encodes the cell at position -(j+1), with boundary zero. -/
def zeroStep (x : Nat) : Nat := (x >>> 1) ^^^ (x ||| (x <<< 1))

def returnStep (x : Nat) : Nat := zeroStep (zeroStep x)

/-- The two-step output after removing its two low bits, expressed using
only right shifts, XOR and OR. -/
def prefixMap (x : Nat) : Nat :=
  ((x >>> 4) ^^^ ((x >>> 3) ||| (x >>> 2))) ^^^
    (((x >>> 3) ^^^ ((x >>> 2) ||| (x >>> 1))) |||
      ((x >>> 2) ^^^ ((x >>> 1) ||| x)))

theorem shift_right_add (x a b : Nat) :
    (x >>> a) >>> b = x >>> (a+b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem shift_left_one_cancel (x k : Nat) :
    (x <<< 1) >>> (k+1) = x >>> k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have h : 1 ≤ k+1+i := by omega
  have e : k+1+i-1 = k+i := by omega
  simp [h, e]

theorem zeroStep_shift_succ (x k : Nat) :
    zeroStep x >>> (k+1) =
      (x >>> (k+2)) ^^^ ((x >>> (k+1)) ||| (x >>> k)) := by
  simp only [zeroStep, Nat.shiftRight_xor_distrib,
    Nat.shiftRight_or_distrib, shift_right_add, shift_left_one_cancel]
  congr 2 <;> omega

theorem prefixMap_eq (x : Nat) : prefixMap x = returnStep x >>> 2 := by
  unfold returnStep
  rw [zeroStep_shift_succ (zeroStep x) 1,
    zeroStep_shift_succ x 2, zeroStep_shift_succ x 1,
    zeroStep_shift_succ x 0] <;> rfl

theorem prefixMap_shift_right (x : Nat) :
    prefixMap (x >>> 1) = prefixMap x >>> 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [prefixMap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem prefixMap_fixed_half (x : Nat) (hx : prefixMap x = x) :
    prefixMap (x/2) = x/2 := by
  have h := prefixMap_shift_right x
  rw [hx] at h
  simpa [Nat.shiftRight_eq_div_pow] using h

def prefixFixedSet : Finset Nat :=
  {0, 1, 3, 6, 12, 13, 25, 27, 50, 55, 100, 111, 200, 222}

/-- Exact finite verification of the two possible extensions of each valid
tail. The universal theorem below supplies the required induction. -/
theorem prefixFixedSet_extension (x : Nat)
    (ht : x/2 ∈ prefixFixedSet) (hx : prefixMap x = x) :
    x ∈ prefixFixedSet := by
  have hr : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 ∨
      x = 12 ∨ x = 13 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨
      x = 50 ∨ x = 51 ∨ x = 54 ∨ x = 55 ∨ x = 100 ∨ x = 101 ∨
      x = 110 ∨ x = 111 ∨ x = 200 ∨ x = 201 ∨ x = 222 ∨ x = 223 ∨
      x = 400 ∨ x = 401 ∨ x = 444 ∨ x = 445 := by
    simp only [prefixFixedSet, Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hx <;> decide

theorem prefixMap_fixed_iff (x : Nat) :
    prefixMap x = x ↔ x ∈ prefixFixedSet := by
  constructor
  · have only_if : ∀ n : Nat, prefixMap n = n → n ∈ prefixFixedSet := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        by_cases hz : n = 0
        · subst n
          decide
        · have hlt : n/2 < n := Nat.div_lt_self (by omega) (by decide)
          exact prefixFixedSet_extension n
            (ih (n/2) hlt (prefixMap_fixed_half n hn)) hn
    exact only_if x
  · intro hx
    simp only [prefixFixedSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prefix_extension_iff (x : Nat) :
    returnStep x >>> 2 = x ↔ x ∈ prefixFixedSet := by
  rw [← prefixMap_eq]
  exact prefixMap_fixed_iff x

theorem odd_prefix_extensions (x : Nat)
    (he : returnStep x >>> 2 = x)
    (hi : x % 2 = 1) (ho : returnStep x % 2 = 1) :
    x = 3 ∨ x = 13 ∨ x = 27 := by
  have hx := (prefix_extension_iff x).mp he
  simp only [prefixFixedSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hi ho <;> decide

/-- Every odd seed with this exact prefix extension has failed the black
constraint by step 2, 4, or 6. This excludes only the prefix-extension class. -/
theorem prefix_extension_fails_by_six (x : Nat)
    (he : returnStep x >>> 2 = x) (hi : x % 2 = 1) :
    returnStep x % 2 = 0 ∨
      returnStep (returnStep x) % 2 = 0 ∨
      returnStep (returnStep (returnStep x)) % 2 = 0 := by
  have hx := (prefix_extension_iff x).mp he
  simp only [prefixFixedSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hi <;> decide

end MathFleetW21Rule30.BoundaryResearch
