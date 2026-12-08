import SplitForestValuations

namespace Erdos1052.SplitForestDyadic

/-- Product of the numerators of the ordinary Euler factors. -/
def eulerNum (xs : List Nat) : Nat := (xs.map Nat.succ).prod

private theorem aggregate {xs : List Nat} {b s : Nat → Nat} {children : Nat → List Nat}
    (fact : ∀ p ∈ xs, p + 1 = 2 ^ b p * 53 ^ s p * (children p).prod) :
    eulerNum xs = 2 ^ (xs.map b).sum * 53 ^ (xs.map s).sum * (xs.flatMap children).prod := by
  induction xs with
  | nil => simp [eulerNum]
  | cons p xs ih =>
    have hp := fact p (by simp)
    have tail := ih (fun q hq => fact q (by simp [hq]))
    change (p + 1) * eulerNum xs = _
    rw [hp, tail]
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.prod_append_nat, Nat.pow_add]
    ac_rfl

/-- Each nonroot vertex occurs exactly once among the child factors.
Multiplication cancels those factors and leaves precisely the root product. -/
theorem forestCancellation {xs roots : List Nat} {b s : Nat → Nat} {children : Nat → List Nat}
    (suppliers : xs.Perm (roots ++ xs.flatMap children))
    (fact : ∀ p ∈ xs, p + 1 = 2 ^ b p * 53 ^ s p * (children p).prod) :
    2 ^ (xs.map b).sum * 53 ^ (xs.map s).sum * xs.prod = roots.prod * eulerNum xs := by
  rw [aggregate fact, suppliers.prod_nat, List.prod_append_nat]
  ac_rfl

theorem eulerLower (xs : List Nat) : xs.prod ≤ eulerNum xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih => exact Nat.mul_le_mul (Nat.le_succ p) ih

theorem eulerUpper {xs : List Nat} {b : Nat → Nat}
    (pos : ∀ p ∈ xs, 0 < p) (bits : ∀ p ∈ xs, 0 < b p) :
    eulerNum xs ≤ 2 ^ (xs.map b).sum * xs.prod := by
  induction xs with
  | nil => simp [eulerNum]
  | cons p xs ih =>
    have hp := pos p (by simp)
    have hb := bits p (by simp)
    have pb : 2 ≤ 2 ^ b p := by
      exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hb
    have step : p + 1 ≤ 2 ^ b p * p := calc
      p + 1 ≤ 2 * p := by omega
      _ ≤ 2 ^ b p * p := Nat.mul_le_mul_right p pb
    have tail := ih (fun q h => pos q (by simp [h])) (fun q h => bits q (by simp [h]))
    change (p + 1) * eulerNum xs ≤ _
    calc
      _ ≤ (2 ^ b p * p) * (2 ^ (xs.map b).sum * xs.prod) := Nat.mul_le_mul step tail
      _ = _ := by simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add]; ac_rfl

/-- The full Euler product dominates any one of its factors. -/
theorem memberEuler {p : Nat} {xs : List Nat} (h : p ∈ xs) :
    (p + 1) * xs.prod ≤ p * eulerNum xs := by
  induction xs with
  | nil => simp at h
  | cons q xs ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst q
      change (p + 1) * (p * xs.prod) ≤ p * ((p + 1) * eulerNum xs)
      calc
        _ ≤ (p + 1) * (p * eulerNum xs) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (eulerLower xs))
        _ = _ := by ac_rfl
    · change (p + 1) * (q * xs.prod) ≤ p * ((q + 1) * eulerNum xs)
      calc
        _ = q * ((p + 1) * xs.prod) := by ac_rfl
        _ ≤ (q + 1) * (p * eulerNum xs) := Nat.mul_le_mul (Nat.le_succ q) (ih mem)
        _ = _ := by ac_rfl

end Erdos1052.SplitForestDyadic
