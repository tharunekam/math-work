import OMAReductions.W844PackedCount

/-! Fixed-width population count for the 128-bit words in the four-slope
prime table. The three pairwise sums and their integrity proof specialize the
W844 packed population-count argument to 16 nonnegative 8-bit lanes. -/

namespace W854.Prefix128
open Finset W844.PackedCount

def step (selector width z : ℕ) : ℕ :=
  (z &&& selector) + ((z / 2^width) &&& selector)

private theorem step_pair (selector w n z : ℕ) (h : selector = mask w n) :
    step selector w z = pair w n z := by simp only [step, h, pair, low]

def lanes (z : ℕ) : ℕ :=
  step 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f 4
    (step 0x33333333333333333333333333333333 2
      (step 0x55555555555555555555555555555555 1 z))

private theorem lanes_pair (z : ℕ) :
    lanes z = pair 4 16 (pair 2 32 (pair 1 64 z)) := by
  unfold lanes
  rw [step_pair 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f 4 16 _ (by decide +kernel),
      step_pair 0x33333333333333333333333333333333 2 32 _ (by decide +kernel),
      step_pair 0x55555555555555555555555555555555 1 64 _ (by decide +kernel)]

private theorem lane_digits (z : ℕ) :
    digitSum 8 16 (lanes z) = digitSum 1 128 z := by
  rw [lanes_pair]
  calc
    _ = digitSum 4 32 (pair 2 32 (pair 1 64 z)) := pair_digits (w:=4) (by decide) 16 _
    _ = digitSum 2 64 (pair 1 64 z) := pair_digits (w:=2) (by decide) 32 _
    _ = digitSum 1 128 z := pair_digits (w:=1) (by decide) 64 _

private theorem lanes_mod (z : ℕ) :
    lanes z % 255 = ∑ i ∈ range 128, (z.testBit i).toNat := by
  have below : lanes z < (2^8)^16 := by
    rw [lanes_pair]
    exact pair_bound (w:=4) (by decide) 16 _
  have h := digits_mod (w:=8) (by decide) 16 (lanes z) below
  rw [lane_digits, bit_sum] at h
  have bound : (∑ i ∈ range 128, (z.testBit i).toNat) ≤ 128 := by
    calc
      _ ≤ ∑ _i ∈ range 128, 1 := sum_le_sum fun i _ => by cases z.testBit i <;> decide
      _ = _ := by simp
  change lanes z % 255 = _
  exact Eq.trans h (Nat.mod_eq_of_lt (by omega))

def rank (word len : ℕ) : ℕ := lanes (word % 2^len) % 255

theorem rank_eq (word len : ℕ) (small : len ≤ 128) :
    rank word len = ∑ i ∈ range len, (word.testBit i).toNat := by
  rw [rank, lanes_mod]
  rw [← sum_filter_add_sum_filter_not (s := range 128) (p := fun i => i < len)]
  have base : (range 128).filter (fun i => i < len) = range len := by
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  have tail : (∑ i ∈ (range 128).filter (fun i => ¬ i < len),
      ((word % 2^len).testBit i).toNat) = 0 := by
    apply sum_eq_zero
    intro i hi
    have outside := (mem_filter.mp hi).2
    simp [Nat.testBit_mod_two_pow, outside]
  rw [base, tail, add_zero]
  refine sum_congr rfl fun i hi => ?_
  simp [Nat.testBit_mod_two_pow, mem_range.mp hi]

end W854.Prefix128
