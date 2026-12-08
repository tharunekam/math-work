import SplitForestCancellation

namespace Erdos1052.SplitForestDyadic

private theorem lengthEuler {xs : List Nat} (ordinary : ∀ p ∈ xs, 3 ≤ p) :
    3 ^ xs.length * eulerNum xs ≤ 4 ^ xs.length * xs.prod := by
  induction xs with
  | nil => simp [eulerNum]
  | cons p xs ih =>
    have hp := ordinary p (by simp)
    have one : 3 * (p + 1) ≤ 4 * p := by omega
    have tail := ih (fun q h => ordinary q (by simp [h]))
    change 3 ^ (xs.length + 1) * ((p + 1) * eulerNum xs) ≤
      4 ^ (xs.length + 1) * (p * xs.prod)
    calc
      _ = (3 * (p + 1)) * (3 ^ xs.length * eulerNum xs) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (4 * p) * (4 ^ xs.length * xs.prod) := Nat.mul_le_mul one tail
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem lengthBits {xs : List Nat} {b : Nat → Nat} (bits : ∀ p ∈ xs, 0 < b p) :
    xs.length ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := bits p (by simp)
    have tail := ih (fun q h => bits q (by simp [h]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Ordinary primes contribute at most 4/3 per binary valuation bit. -/
theorem ordinaryEulerUpper {xs : List Nat} {b : Nat → Nat}
    (ordinary : ∀ p ∈ xs, 3 ≤ p) (bits : ∀ p ∈ xs, 0 < b p) :
    3 ^ (xs.map b).sum * eulerNum xs ≤ 4 ^ (xs.map b).sum * xs.prod := by
  obtain ⟨extra, extraEq⟩ := Nat.exists_eq_add_of_le (lengthBits bits)
  rw [extraEq, Nat.pow_add, Nat.pow_add]
  calc
    _ = 3 ^ extra * (3 ^ xs.length * eulerNum xs) := by ac_rfl
    _ ≤ 4 ^ extra * (4 ^ xs.length * xs.prod) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _) (lengthEuler ordinary)
    _ = _ := by ac_rfl

/-- The coefficient error L/A implies a strict three-halves bound as soon as A > 3L. -/
theorem coefficientBelowThreeHalves {A L F T : Nat} (large : 3 * L < A) (pos : 0 < T)
    (upper : (A - L) * F ≤ A * T) : 2 * F < 3 * T := by
  have gap : 2 * A < 3 * (A - L) := by omega
  have cmp : (A - L) * (2 * F) < (A - L) * (3 * T) := calc
    _ = 2 * ((A - L) * F) := by ac_rfl
    _ ≤ 2 * (A * T) := Nat.mul_le_mul_left _ upper
    _ = (2 * A) * T := (Nat.mul_assoc _ _ _).symm
    _ < (3 * (A - L)) * T := Nat.mul_lt_mul_of_pos_right gap pos
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left cmp

private theorem binaryGrowth {B : Nat} (pos : 0 < B) : 3 * 4 ^ B ≤ 2 * (3 ^ B * 2 ^ B) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [← Nat.mul_pow]
  change 3 * 4 ^ (t + 1) ≤ 2 * 6 ^ (t + 1)
  rw [Nat.pow_succ, Nat.pow_succ]
  have step := Nat.pow_le_pow_left (by decide : 4 ≤ 6) t
  omega

/-- Every nonempty ordinary forest with root product below three-halves of 53^m
uses strictly fewer than m copies of 53 among all its vertex successors. -/
theorem ordinarySectorPositiveDeficit {xs roots : List Nat} {b s : Nat → Nat} {ch : Nat → List Nat}
    {m : Nat} (nonempty : xs ≠ []) (ordinary : ∀ p ∈ xs, 3 ≤ p)
    (bits : ∀ p ∈ xs, 0 < b p) (supply : xs.Perm (roots ++ xs.flatMap ch))
    (factor : ∀ p ∈ xs, p + 1 = 2 ^ b p * 53 ^ s p * (ch p).prod)
    (size : 2 * roots.prod < 3 * 53 ^ m) : (xs.map s).sum < m := by
  let B := (xs.map b).sum
  let V := (xs.map s).sum
  have Dpos : 0 < xs.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun q h => by
    have := ordinary q h
    omega)
  have len : 0 < xs.length := List.length_pos_iff.mpr nonempty
  have bpos : 0 < B := Nat.lt_of_lt_of_le len (lengthBits bits)
  have cancel : 2 ^ B * 53 ^ V * xs.prod = roots.prod * eulerNum xs :=
    forestCancellation supply factor
  have eu : 3 ^ B * eulerNum xs ≤ 4 ^ B * xs.prod := ordinaryEulerUpper ordinary bits
  apply Nat.lt_of_not_ge
  intro bad
  have mono : 53 ^ m ≤ 53 ^ V := Nat.pow_le_pow_right (by decide) bad
  have weight : 0 < 4 ^ B * xs.prod := Nat.mul_pos (Nat.pow_pos (by decide)) Dpos
  have impossible : 3 * 4 ^ B * (53 ^ V * xs.prod) < 3 * 4 ^ B * (53 ^ V * xs.prod) := calc
    _ ≤ (2 * (3 ^ B * 2 ^ B)) * (53 ^ V * xs.prod) :=
      Nat.mul_le_mul_right _ (binaryGrowth bpos)
    _ = (2 * 3 ^ B) * (2 ^ B * 53 ^ V * xs.prod) := by ac_rfl
    _ = (2 * roots.prod) * (3 ^ B * eulerNum xs) := by rw [cancel]; ac_rfl
    _ ≤ (2 * roots.prod) * (4 ^ B * xs.prod) := Nat.mul_le_mul_left _ eu
    _ < (3 * 53 ^ m) * (4 ^ B * xs.prod) := Nat.mul_lt_mul_of_pos_right size weight
    _ ≤ (3 * 53 ^ V) * (4 ^ B * xs.prod) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ mono)
    _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ impossible

end Erdos1052.SplitForestDyadic
