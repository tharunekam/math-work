import SegmentDonor

/-!
# Transpose the shift and mask in the donated population count

Each residue class uses the same bit mask after shifting the input.
This eliminates the left shift of the class mask from every residue term.
The comparison is with the exact population-count primitive of @tushargupta-hy.
-/

namespace W844.ShiftedCount
open H2Seg H2Pop H1P2E

theorem align (s m r : ℕ) : (s &&& (m <<< r)) >>> r = (s >>> r) &&& m := by
  rw [Nat.shiftRight_and_distrib]
  have cancel : (m <<< r) >>> r = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rw [cancel]

/-- Accumulate all residue classes using a single mask. -/
def accumulated (s mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => accumulated s mask r + ((s >>> r) &&& mask)

theorem accumulated_eq (s g d n : ℕ) : accumulated s (periodic g d) n = classSum s g d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change accumulated s (periodic g d) n + _ =
      classSum s g d n + ((s &&& (periodic g d <<< n)) >>> n)
    rw [ih, align]

abbrev Level := ℕ × ℕ × ℕ × ℕ

/-- The selected level has the same bound and modulus as the source evaluator. -/
def countList (s len : ℕ) : List Level → ℕ
  | [] => 0
  | v :: rest =>
    if len ≤ v.1 then
      accumulated s (periodic v.2.1 v.2.2.1) v.2.1 % v.2.2.2
    else countList s len rest

theorem countList_eq (s len : ℕ) (ls : List Level) : countList s len ls = ecntL s len ls := by
  induction ls with
  | nil => rfl
  | cons v rest ih =>
    change (if len ≤ v.1 then accumulated s (periodic v.2.1 v.2.2.1) v.2.1 % v.2.2.2
      else countList s len rest) =
      Bool.rec (motive := fun _ => ℕ) (ecntL s len rest)
        (classSum s v.2.1 v.2.2.1 v.2.1 % v.2.2.2) (Nat.ble len v.1)
    cases hb : Nat.ble len v.1 with
    | true =>
      rw [if_pos (Nat.ble_eq.mp hb), accumulated_eq]
    | false =>
      have hn : ¬ len ≤ v.1 := fun h => by
        rw [Nat.ble_eq_true_of_le h] at hb
        exact absurd hb (by decide)
      rw [if_neg hn]
      exact ih

def count (s len : ℕ) : ℕ := countList s len levels

theorem count_eq (s len : ℕ) : count s len = ecnt s len := countList_eq s len levels

theorem specification {s len N : ℕ} (fits : s < 2^len) (small : len ≤ 524286)
    (within : len ≤ N) : count s len = cntBits s N := by
  rw [count_eq]
  exact ecnt_spec fits small within

theorem mixed_64 : count 0x60f1e5bca78e305b 64 = 33 := by decide +kernel

#print axioms align
#print axioms accumulated_eq
#print axioms countList_eq
#print axioms specification
#print axioms mixed_64

end W844.ShiftedCount
