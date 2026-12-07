prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.TacticsExtra
import Init.Omega

namespace A262982Window

def clippedShift (b off width shift : Nat) : Nat :=
  if off + width ≤ shift then 0
  else (if shift ≤ off then b >>> (off - shift) else b <<< (shift - off)) &&&
    (2 ^ width - 1)

theorem clippedShift_sound {b off width shift n : Nat}
    (h : (clippedShift b off width shift).testBit n = true) :
    shift ≤ off + n ∧ b.testBit (off + n - shift) = true := by
  by_cases ho : off + width ≤ shift
  · simp [clippedShift, ho] at h
  · simp only [clippedShift, if_neg ho, Nat.testBit_and, Bool.and_eq_true] at h
    have hh := h.1
    by_cases hs : shift ≤ off
    · rw [if_pos hs, Nat.testBit_shiftRight] at hh
      have he : off - shift + n = off + n - shift := by omega
      rw [he] at hh
      exact ⟨by omega, hh⟩
    · rw [if_neg hs, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
      have he : n - (shift - off) = off + n - shift := by omega
      rw [he] at hh
      exact ⟨by omega, hh.2⟩

def pairFold (f : Nat → Nat) (k : Nat) : Nat × Nat :=
  Nat.rec (0, 0) (fun m v => (v.1 ||| f m, v.2 ||| (v.1 &&& f m))) k

theorem pairFold_succ (f : Nat → Nat) (k : Nat) :
    pairFold f (k + 1) =
    ((pairFold f k).1 ||| f k, (pairFold f k).2 ||| ((pairFold f k).1 &&& f k)) := rfl

theorem pairFold_sound (f : Nat → Nat) (k : Nat) :
    (∀ n, (pairFold f k).1.testBit n = true →
      ∃ i, i < k ∧ (f i).testBit n = true) ∧
    (∀ n, (pairFold f k).2.testBit n = true →
      ∃ i j, i ≠ j ∧ (f i).testBit n = true ∧ (f j).testBit n = true) := by
  induction k with
  | zero =>
    have h0 : pairFold f 0 = (0, 0) := rfl
    simp [h0]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro n h
      simp only [pairFold_succ, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi, hb⟩ := ih1 n h
        exact ⟨i, by omega, hb⟩
      · exact ⟨k, by omega, h⟩
    · intro n h
      simp only [pairFold_succ, Nat.testBit_or, Nat.testBit_and,
        Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact ih2 n h
      · obtain ⟨i, hi, hb⟩ := ih1 n h1
        exact ⟨i, k, by omega, hb, h2⟩

theorem projected_mask {mask off width n : Nat}
    (h : mask.testBit (off + n) = true) (hn : n < width) :
    ((mask >>> off) &&& (2 ^ width - 1)).testBit n = true := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, h]
  simp [hn]

end A262982Window

#print axioms A262982Window.clippedShift_sound
#print axioms A262982Window.pairFold_sound
#print axioms A262982Window.projected_mask
