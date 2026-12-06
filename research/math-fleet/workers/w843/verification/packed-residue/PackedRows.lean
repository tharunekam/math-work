prelude
import Init.Data.Nat.Lemmas
import Init.Omega

/-! Encode a list of nonnegative, weighted residues in the digits of one natural number. -/

namespace Fleet687.PackedRows

abbrev Samples := List (Nat × Nat)

private def sumBy (f : Nat × Nat → Nat) : Samples → Nat
  | [] => 0
  | s :: ss => f s + sumBy f ss

def weight (ss : Samples) : Nat := sumBy Prod.snd ss

def mass (ss : Samples) (p r : Nat) : Nat :=
  sumBy (fun s => if s.1 % p = r then s.2 else 0) ss

def encoded (b p : Nat) (ss : Samples) : Nat :=
  sumBy (fun s => s.2 * b ^ (s.1 % p)) ss

private def low (b p r : Nat) (ss : Samples) : Nat :=
  sumBy (fun s => if s.1 % p < r then s.2 * b ^ (s.1 % p) else 0) ss

private def high (b p r : Nat) (ss : Samples) : Nat :=
  sumBy (fun s => if r < s.1 % p then s.2 * b ^ (s.1 % p - (r+1)) else 0) ss

private theorem split (b p r : Nat) (ss : Samples) :
    encoded b p ss = low b p r ss + b^r * (mass ss p r + b * high b p r ss) := by
  induction ss with
  | nil => simp [encoded, low, high, mass, sumBy]
  | cons s ss ih =>
    change s.2 * b ^ (s.1 % p) + encoded b p ss =
      ((if s.1 % p < r then s.2 * b ^ (s.1 % p) else 0) + low b p r ss) +
      b ^ r * (((if s.1 % p = r then s.2 else 0) + mass ss p r) +
        b * ((if r < s.1 % p then s.2 * b ^ (s.1 % p - (r+1)) else 0) + high b p r ss))
    rw [ih]
    rcases Nat.lt_trichotomy (s.1 % p) r with lt | eq | gt
    · simp only [if_pos lt, if_neg (Nat.ne_of_lt lt), if_neg (Nat.not_lt_of_ge (Nat.le_of_lt lt)),
        Nat.zero_add, Nat.add_assoc]
    · simp only [eq, Nat.lt_irrefl, if_false, if_true, Nat.zero_add, Nat.mul_add]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.mul_left_comm, Nat.mul_comm]
    · have expo : b ^ (s.1 % p) = b ^ (s.1 % p - (r+1)) * b * b^r := by
        calc
          b ^ (s.1 % p) = b ^ ((s.1 % p - (r+1)) + (r+1)) := by congr 1; omega
          _ = _ := by rw [Nat.pow_add, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      simp only [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt)), if_neg (Ne.symm (Nat.ne_of_lt gt)),
        if_pos gt, Nat.zero_add, Nat.mul_add, expo]
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_left_comm, Nat.mul_comm]

private theorem low_le (b p r : Nat) (hb : 0 < b) (ss : Samples) :
    low b p (r+1) ss ≤ weight ss * b^r := by
  induction ss with
  | nil => simp [low, weight, sumBy]
  | cons s ss ih =>
    change (if s.1 % p < r+1 then s.2 * b ^ (s.1 % p) else 0) + low b p (r+1) ss ≤
      (s.2 + weight ss) * b^r
    rw [Nat.add_mul]
    apply Nat.add_le_add _ ih
    split
    · next h => exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
    · exact Nat.zero_le _

private theorem mass_le (ss : Samples) (p r : Nat) : mass ss p r ≤ weight ss := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    change (if s.1 % p = r then s.2 else 0) + mass ss p r ≤ s.2 + weight ss
    apply Nat.add_le_add _ ih
    split <;> omega

/-- With every weight together smaller than the radix, digit extraction returns the exact residue mass. -/
theorem digit_eq_mass (b p r : Nat) (ss : Samples) (cap : weight ss < b) :
    encoded b p ss / b^r % b = mass ss p r := by
  have hb : 0 < b := by omega
  have lower : low b p r ss < b^r := by
    cases r with
    | zero =>
      have zero : low b p 0 ss = 0 := by
        clear cap
        induction ss with
        | nil => rfl
        | cons s ss ih =>
          change (if s.1 % p < 0 then s.2 * b ^ (s.1 % p) else 0) + low b p 0 ss = 0
          simp [ih]
      simp [zero]
    | succ r =>
      exact Nat.lt_of_le_of_lt (low_le b p r hb ss)
        (by simpa only [Nat.pow_succ, Nat.mul_comm b] using
          (Nat.mul_lt_mul_of_pos_right cap (Nat.pow_pos hb : 0 < b^r)))
  rw [split, Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt lower, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (mass_le ss p r) cap)]

/-- Check a bounded number of digits from least to most significant. -/
def boundedDigits (b cap : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, n => decide (n % b ≤ cap) && boundedDigits b cap k (n / b)

private theorem bounded_digit (b cap : Nat) (k n r : Nat)
    (checked : boundedDigits b cap k n = true) (hr : r < k) : n / b^r % b ≤ cap := by
  induction k generalizing n r with
  | zero => omega
  | succ k ih =>
    obtain ⟨here, next⟩ := Bool.and_eq_true_iff.mp checked
    cases r with
    | zero => simpa using (of_decide_eq_true here)
    | succ r =>
      have tail := ih (n / b) r next (by omega)
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm b] using tail

/-- One encoded integer certifies every residue bound at the same prime. -/
theorem mass_le_of_bounded_digits (b cap p : Nat) (ss : Samples) (small : weight ss < b)
    (checked : boundedDigits b cap p (encoded b p ss) = true) (r : Nat) (hr : r < p) :
    mass ss p r ≤ cap := by
  rw [← digit_eq_mass b p r ss small]
  exact bounded_digit b cap p _ r checked hr

#print axioms mass_le_of_bounded_digits
#print axioms digit_eq_mass

end Fleet687.PackedRows
