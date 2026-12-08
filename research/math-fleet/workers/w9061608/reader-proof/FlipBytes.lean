import OriginalBit

namespace PageWindow

/-- Reverse the order of the low `2^d` bytes of a natural number. -/
def flip : Nat → Nat → Nat
  | 0, x => x % 256
  | d+1, x =>
    let width := 8 * 2^d
    2^width * flip d x + flip d (x >>> width)

theorem flip_bounded (d x : Nat) : flip d x < 2^(8*2^d) := by
  induction d generalizing x with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ d ih =>
    let w := 8*2^d
    have lo := ih (x >>> w)
    have hi := ih x
    have widths : 8*2^(d+1) = w+w := by dsimp [w]; rw [Nat.pow_succ]; omega
    rw [widths, Nat.pow_add]
    change 2^w * flip d x + flip d (x >>> w) < 2^w * 2^w
    calc
      _ < 2^w * flip d x + 2^w := Nat.add_lt_add_left lo _
      _ = 2^w * (flip d x + 1) := (Nat.mul_succ _ _).symm
      _ ≤ 2^w * 2^w := Nat.mul_le_mul_left _ hi

theorem flip_bit (d x b c : Nat) (hb : b < 2^d) (hc : c < 8) :
    (flip d x).testBit (8*(2^d-1-b)+c) = x.testBit (8*b+c) := by
  induction d generalizing x b with
  | zero =>
    have be : b=0 := by simpa using hb
    subst b
    have value : (x % 2^8).testBit c = x.testBit c := by rw [Nat.testBit_mod_two_pow]; simp only [decide_eq_true hc, Bool.true_and]
    simpa [flip] using value
  | succ d ih =>
    let k := 2^d
    have twice : 2^(d+1) = k+k := by dsimp [k]; rw [Nat.pow_succ]; omega
    rw [twice] at hb ⊢
    rw [flip, Nat.testBit_two_pow_mul_add _ (flip_bounded d (x >>> (8*k)))]
    by_cases half : b < k
    · have large : ¬ 8 * (k+k-1-b)+c < 8*k := by omega
      have index : 8*(k+k-1-b)+c-8*k = 8*(k-1-b)+c := by omega
      rw [if_neg large, index]
      exact ih x b half
    · have small : 8*(k+k-1-b)+c < 8*k := by omega
      have sub : b-k < k := by omega
      have index : 8*(k+k-1-b)+c = 8*(k-1-(b-k))+c := by omega
      rw [if_pos small, index, ih (x >>> (8*k)) (b-k) sub, Nat.testBit_shiftRight]
      congr 1
      omega

theorem flip_point (x r : Nat) (small : r < 4096) :
    (flip 9 x).testBit (4095-r) = x.testBit (8*(r/8) + (7-r%8)) := by
  have h := flip_bit 9 x (r/8) (7-r%8) (by change r/8 < 512; omega) (by omega)
  change (flip 9 x).testBit (8*(512-1-r/8) + (7-r%8)) = _ at h
  have idx : 4095-r = 8*(512-1-r/8) + (7-r%8) := by omega
  rw [idx]
  exact h

theorem originalBit_flip (old new : Nat → Nat) (pages : ∀ i, new i = flip 9 (old i))
    (offset : Nat) :
    originalBit old offset = (if streamBit new offset then 1 else 0) := by
  apply originalBit_eq
  intro q r hr
  rw [pages q, flip_point _ _ hr]

end PageWindow

#print axioms PageWindow.originalBit_flip
