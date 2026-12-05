import Lean

/-!
# The residue-seven stratum of Sun's restricted four-square conjecture

The six-variable predicate below reproduces the body of `OeisA308734.A`.
The residue class forces the two binary exponents to be zero or one,
and forbids them from both being one.
-/

namespace A308734Primitive

def Represented (n : Nat) : Prop :=
  ∃ a b c d x y : Nat, n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2

private theorem square_pow_swap (p e : Nat) : (p ^ e) ^ 2 = (p ^ 2) ^ e := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]

private theorem square_offset (a b p : Nat) :
    (2 ^ a * p ^ b) ^ 2 = 4 ^ a * (p ^ 2) ^ b := by
  rw [Nat.mul_pow, square_pow_swap, square_pow_swap]

private theorem square_residue (x : Nat) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

private theorem unit_power (p e : Nat) (h : p % 8 = 1) : p ^ e % 8 = 1 := by
  rw [Nat.pow_mod, h, Nat.one_pow]

private theorem offset_residue (a b p : Nat) (h : p % 8 = 1) :
    4 ^ a * p ^ b % 8 = (if a = 0 then 1 else if a = 1 then 4 else 0) := by
  rw [Nat.mul_mod, unit_power p b h, Nat.mul_one, Nat.mod_mod]
  cases a with
  | zero => decide
  | succ a =>
    cases a with
    | zero => decide
    | succ a =>
      change 4 ^ (a + 2) % 8 = 0
      rw [Nat.pow_add, Nat.mul_mod]
      simp

private theorem small_exponents (a b c d x y n : Nat)
    (hn : n % 8 = 7)
    (h : n = 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d + x ^ 2 + y ^ 2) :
    (a = 0 ∧ c = 0) ∨ (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) := by
  have ha := offset_residue a b 9 (by decide)
  have hc := offset_residue c d 25 (by decide)
  have hx := square_residue x
  have hy := square_residue y
  split at ha <;> split at hc <;> (try split at ha) <;> (try split at hc) <;> omega

/-- On the residue class 7 modulo 8, exactly three smooth-offset shapes suffice.
The unrestricted square roots retain their full natural-number range. -/
theorem seven_mod_eight_iff (n : Nat) (hn : n % 8 = 7) :
    Represented n ↔ ∃ b d x y : Nat,
      n = 9 ^ b + 25 ^ d + x ^ 2 + y ^ 2 ∨
      n = 4 * 9 ^ b + 25 ^ d + x ^ 2 + y ^ 2 ∨
      n = 9 ^ b + 4 * 25 ^ d + x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨a, b, c, d, x, y, h⟩
    rw [square_offset, square_offset] at h
    change n = 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d + x ^ 2 + y ^ 2 at h
    refine ⟨b, d, x, y, ?_⟩
    rcases small_exponents a b c d x y n hn h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa using h))
  · rintro ⟨b, d, x, y, h | h | h⟩
    · refine ⟨0, b, 0, d, x, y, ?_⟩
      rw [square_offset, square_offset]
      simpa only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] using h
    · refine ⟨1, b, 0, d, x, y, ?_⟩
      rw [square_offset, square_offset]
      simpa only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] using h
    · refine ⟨0, b, 1, d, x, y, ?_⟩
      rw [square_offset, square_offset]
      simpa only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] using h

private theorem square_parity (x : Nat) :
    (x ^ 2 % 8 = 1 ↔ x % 2 = 1) ∧
    (x ^ 2 % 8 = 4 ↔ x % 4 = 2) := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> omega

/-- In the odd-offset case the unrestricted squares can be ordered with their
first root 2 modulo 4 and their second root odd. In each mixed-offset case
both unrestricted roots must be odd. -/
theorem seven_mod_eight_normal_form (n : Nat) (hn : n % 8 = 7) :
    Represented n ↔ ∃ b d x y : Nat, y % 2 = 1 ∧
      ((x % 4 = 2 ∧ n = 9 ^ b + 25 ^ d + x ^ 2 + y ^ 2) ∨
       (x % 2 = 1 ∧
        (n = 4 * 9 ^ b + 25 ^ d + x ^ 2 + y ^ 2 ∨
         n = 9 ^ b + 4 * 25 ^ d + x ^ 2 + y ^ 2))) := by
  rw [seven_mod_eight_iff n hn]
  constructor
  · rintro ⟨b, d, x, y, offsets⟩
    have h₉ := unit_power 9 b (by decide)
    have h₂₅ := unit_power 25 d (by decide)
    have hx := square_residue x
    have hy := square_residue y
    obtain ⟨hxo, hxe⟩ := square_parity x
    obtain ⟨hyo, hye⟩ := square_parity y
    rcases offsets with h | h | h
    · have hp : (x ^ 2 % 8 = 4 ∧ y ^ 2 % 8 = 1) ∨
          (x ^ 2 % 8 = 1 ∧ y ^ 2 % 8 = 4) := by omega
      rcases hp with ⟨xe, yo⟩ | ⟨xo, ye⟩
      · exact ⟨b, d, x, y, hyo.mp yo, Or.inl ⟨hxe.mp xe, h⟩⟩
      · exact ⟨b, d, y, x, hxo.mp xo, Or.inl ⟨hye.mp ye, by omega⟩⟩
    · have hp : x ^ 2 % 8 = 1 ∧ y ^ 2 % 8 = 1 := by omega
      exact ⟨b, d, x, y, hyo.mp hp.2, Or.inr ⟨hxo.mp hp.1, Or.inl h⟩⟩
    · have hp : x ^ 2 % 8 = 1 ∧ y ^ 2 % 8 = 1 := by omega
      exact ⟨b, d, x, y, hyo.mp hp.2, Or.inr ⟨hxo.mp hp.1, Or.inr h⟩⟩
  · rintro ⟨b, d, x, y, _, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact ⟨b, d, x, y, Or.inl h⟩
    · exact ⟨b, d, x, y, Or.inr h⟩

end A308734Primitive

#print axioms A308734Primitive.seven_mod_eight_iff

#print axioms A308734Primitive.seven_mod_eight_normal_form
