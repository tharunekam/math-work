import Init

/-! Count all named graph neighborhoods in parallel. Each row uses one base-2²² digit. -/
namespace W402.ParallelDegrees

def slot (value index : Nat) : Nat := (value >>> (22*index)) % 2^22

private theorem slot_zero (x : Nat) : slot x 0 = x % 4194304 := by rfl

private theorem slot_succ (x i : Nat) : slot x (i+1) = slot (x/4194304) i := by
  simp only [slot, Nat.mul_succ, Nat.add_comm (22*i) 22, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 22]

private theorem slot_add (x y i : Nat)
    (small : ∀ j, j ≤ i → slot x j + slot y j < 4194304) :
    slot (x+y) i = slot x i + slot y i := by
  induction i generalizing x y with
  | zero =>
    have head := small 0 (by omega)
    simp only [slot_zero] at head ⊢
    omega
  | succ i ih =>
    have head := small 0 (by omega)
    simp only [slot_zero] at head
    have advance : (x+y)/4194304 = x/4194304 + y/4194304 := by omega
    rw [slot_succ (x+y), slot_succ x, slot_succ y, advance]
    apply ih
    intro j hj
    rw [← slot_succ, ← slot_succ]
    exact small (j+1) (by omega)

def units : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001

private theorem units_checked : ∀ i : Fin 21, slot units i.val = 1 := by
  decide +kernel

def column (bits index : Nat) : Nat := (bits >>> index) &&& units

private theorem column_slot (bits index row : Nat) (bound : row < 21) :
    slot (column bits index) row = if bits.testBit (22*row+index) then 1 else 0 := by
  have marker := units_checked ⟨row, bound⟩
  change (units >>> (22*row)) % 2^22 = 1 at marker
  unfold slot column
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, marker, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^22), ← Nat.shiftRight_add, Nat.add_comm index (22*row)]
  let value := bits >>> (22*row+index)
  have atZero : value.testBit 0 = bits.testBit (22*row+index) := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  cases h : bits.testBit (22*row+index) with
  | false =>
    exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr (atZero.trans h)
  | true =>
    exact Nat.mod_two_eq_one_iff_testBit_zero.mpr (atZero.trans h)

def count (bits start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => count bits start k + if bits.testBit (start+k) then 1 else 0

private theorem count_le (bits start width : Nat) : count bits start width ≤ width := by
  induction width with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change count bits start k + (if bits.testBit (start+k) then 1 else 0) ≤ k+1
    split <;> omega

def counts (bits : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => counts bits k + column bits k

theorem counts_slot (bits width : Nat) (narrow : width ≤ 21) (row : Nat) (inside : row < 21) :
    slot (counts bits width) row = count bits (22*row) width := by
  induction width generalizing row with
  | zero => simp [counts,slot,count]
  | succ k ih =>
    have prior : k ≤ 21 := by omega
    have safe (j : Nat) (le : j ≤ row) : slot (counts bits k) j + slot (column bits k) j < 4194304 := by
      have bounded : j < 21 := by omega
      rw [ih prior j bounded, column_slot bits k j bounded]
      have low := count_le bits (22*j) k
      split <;> omega
    change slot (counts bits k + column bits k) row =
      count bits (22*row) k + (if bits.testBit (22*row+k) then 1 else 0)
    rw [slot_add _ _ _ safe, ih prior row inside, column_slot bits k row inside]

end W402.ParallelDegrees

#print axioms W402.ParallelDegrees.counts_slot
