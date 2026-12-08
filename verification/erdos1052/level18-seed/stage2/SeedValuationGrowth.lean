import Init

namespace SeedValuationGrowth

def positiveCount (xs : List Nat) : Nat := (xs.filter (· != 0)).length

/-- At each entry the starting deficit and the preceding exponents can cover that entry. -/
def PrefixBound (D : Nat) (xs : List Nat) : Prop :=
  ∀ (left : List Nat) (a : Nat) (right : List Nat), xs = left ++ a :: right → a ≤ D + left.sum

theorem prefix_of_suffix {D m : Nat} {xs : List Nat} (total : m = D + xs.sum)
    (suffix : ∀ (left : List Nat) (a : Nat) (right : List Nat), xs = left ++ a :: right →
      a + (a :: right).sum ≤ m) : PrefixBound D xs := by
  intro left a right eqn
  have h := suffix left a right eqn
  rw [eqn, List.sum_append] at total
  omega

/-- A positive row at most doubles the available sum. A zero row leaves it fixed. -/
theorem growth {xs : List Nat} {D : Nat} (h : PrefixBound D xs) :
    D + xs.sum ≤ 2 ^ positiveCount xs * D := by
  induction xs generalizing D with
  | nil => simp [positiveCount]
  | cons a xs ih =>
    have head : a ≤ D := by simpa using h [] a xs rfl
    have tail : PrefixBound (D+a) xs := by
      intro left v right eqn
      have step := h (a :: left) v right (by rw [eqn]; rfl)
      simpa [List.sum_cons, Nat.add_assoc] using step
    have rest := ih tail
    rw [List.sum_cons, ← Nat.add_assoc]
    by_cases zero : a = 0
    · subst a
      simpa [positiveCount] using rest
    · have count : positiveCount (a :: xs) = positiveCount xs + 1 := by
        simp [positiveCount, zero]
      calc
        _ ≤ 2 ^ positiveCount xs * (D+a) := rest
        _ ≤ 2 ^ positiveCount xs * (2*D) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ positiveCount (a :: xs) * D := by rw [count, Nat.pow_succ]; ac_rfl

theorem count_le_pred_length {xs : List Nat} (marked : 0 ∈ xs) :
    positiveCount xs ≤ xs.length - 1 := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem marked
  have hl := List.length_filter_le (fun n : Nat => n != 0) left
  have hr := List.length_filter_le (fun n : Nat => n != 0) right
  simp [positiveCount, List.filter_append, List.length_append]
  omega

/-- Use either the growth bound below the split or the coefficient bound above it. -/
private theorem uniform {m D S t r P split d : Nat}
    (total : m = D+S) (count : t ≤ r) (grow : m ≤ 2^t * D)
    (budget : 2*P*2057^r * 53^S ≤ 53^m + 1)
    (positive : 0 < d) (small : 2^split * (d-1) < m)
    (large : 53^(d-1)+1 < 2*P*2057^(split+1)) : d ≤ D := by
  by_cases done_ : d ≤ D
  · exact done_
  · have low : D ≤ d-1 := by omega
    by_cases few : r ≤ split
    · have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans count few)
      have bound := Nat.mul_le_mul pow low
      omega
    · have more : split+1 ≤ r := by omega
      have coef := Nat.mul_le_mul_left (2*P)
        (Nat.pow_le_pow_right (by decide : 0 < 2057) more)
      have pd := Nat.pow_le_pow_right (by decide : 0 < 53) low
      have factor : 53^D + 1 < 2*P*2057^r := by omega
      have mul := Nat.mul_lt_mul_of_pos_right factor (Nat.pow_pos (by decide : 0 < 53) (n := S))
      rw [Nat.add_one_mul, ← Nat.pow_add, ← total] at mul
      have posS : 0 < 53^S := Nat.pow_pos (by decide)
      omega

/-- Without a separate prime lower bound, every factor has the lower coefficient 2057. -/
theorem pure {D S t k : Nat} (nonempty : 0 < k) (total : 262144 = D+S)
    (count : t ≤ k-1) (grow : 262144 ≤ 2^t * D)
    (budget : 2 * 2057^k * 53^S ≤ 53^262144 + 1) : 29 ≤ D := by
  have b : 2*2057*2057^(k-1) = 2*2057^k := by
    conv => rhs; arg 2; rw [show k = (k-1)+1 by omega, Nat.pow_succ]
    ac_rfl
  exact uniform (P := 2057) (split := 13) total count grow (b ▸ budget)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem triple {D S t k : Nat} (nonempty : 0 < k) (total : 786432 = D+S)
    (count : t ≤ k-1) (grow : 786432 ≤ 2^t * D)
    (budget : 2 * 2057^k * 53^S ≤ 53^786432 + 1) : 31 ≤ D := by
  have b : 2*2057*2057^(k-1) = 2*2057^k := by
    conv => rhs; arg 2; rw [show k = (k-1)+1 by omega, Nat.pow_succ]
    ac_rfl
  exact uniform (P := 2057) (split := 14) total count grow (b ▸ budget)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pure_marked {D S t k : Nat} (total : 262144 = D+S)
    (count : t ≤ k-1) (grow : 262144 ≤ 2^t * D)
    (budget : 2*34359738370*2057^(k-1)*53^S ≤ 53^262144 + 1) : 32 ≤ D :=
  uniform (split := 13) total count grow budget
    (by decide) (by decide +kernel) (by decide +kernel)

theorem triple_marked {D S t k : Nat} (total : 786432 = D+S)
    (count : t ≤ k-1) (grow : 786432 ≤ 2^t * D)
    (budget : 2*34359738370*2057^(k-1)*53^S ≤ 53^786432 + 1) : 36 ≤ D :=
  uniform (split := 14) total count grow budget
    (by decide) (by decide +kernel) (by decide +kernel)

/-- The powers and product coefficients at the four minimizing row counts
satisfy both scalar constraints at the claimed deficits. -/
theorem sharp_arithmetic :
    (262144 ≤ 2^14*29 ∧ 2*2057^15 ≤ 53^29) ∧
    (786432 ≤ 2^15*31 ∧ 2*2057^16 ≤ 53^31) ∧
    (262144 ≤ 2^13*32 ∧ 2*34359738370*2057^13 ≤ 53^32) ∧
    (786432 ≤ 2^15*36 ∧ 2*34359738370*2057^15 ≤ 53^36) := by decide +kernel

end SeedValuationGrowth
