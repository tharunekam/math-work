import Mathlib

/-! Carry-free positional encoding of a finite vector of natural coefficients. -/

namespace Erdos66Certificates.SparsePack

/-- Store coefficient `p j` in base-`B` position `j`. -/
def pack {N : ℕ} (B : ℕ) (p : Fin N → ℕ) : ℕ := ∑ j : Fin N, p j * B ^ j.val

private theorem pack_step {N : ℕ} (B : ℕ) (p : Fin (N + 1) → ℕ) :
    pack B p = p 0 + B * pack B (fun i : Fin N => p i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  change p 0 * B^0 + (∑ i : Fin N, p i.succ * B^(i.val+1)) =
    p 0 + ∑ i : Fin N, B * (p i.succ * B^i.val)
  rw [pow_zero, mul_one]
  apply congrArg (p 0 + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Extract a digit from a packed finite vector by division and remainder. -/
theorem pack_digit {N B : ℕ} (hB : 1 < B) (p : Fin N → ℕ)
    (hp : ∀ j, p j < B) (j : Fin N) : (pack B p / B ^ j.val) % B = p j := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ N ih =>
    refine Fin.cases (motive := fun k : Fin (N+1) => (pack B p / B ^ k.val) % B = p k)
      ?_ (fun i => ?_) j
    · change (pack B p / B^0) % B = p 0
      rw [pow_zero, Nat.div_one, pack_step B p]
      simp [Nat.mod_eq_of_lt (hp 0)]
    · change (pack B p / B^(i.val+1)) % B = p i.succ
      have divide : pack B p / B = pack B (fun i : Fin N => p i.succ) := by
        rw [pack_step B p, Nat.add_mul_div_left _ _ (zero_lt_of_lt hB),
          Nat.div_eq_of_lt (hp 0), zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, divide]
      exact ih (fun t : Fin N => p t.succ) (fun t => hp t.succ) i

/-- Equal packed integers with bounded coefficients have equal digits, including leading zeros. -/
theorem pack_digits_injective {N B : ℕ} (hB : 1 < B) (p q : Fin N → ℕ)
    (hp : ∀ j, p j < B) (hq : ∀ j, q j < B) (he : pack B p = pack B q) :
    ∀ j, p j = q j := by
  intro j
  calc
    p j = (pack B p / B ^ j.val) % B := (pack_digit hB p hp j).symm
    _ = (pack B q / B ^ j.val) % B := congrArg (fun n : ℕ => (n / B ^ j.val) % B) he
    _ = q j := pack_digit hB q hq j

theorem pack_add {N : ℕ} (B : ℕ) (p q : Fin N → ℕ) :
    pack B (fun j => p j + q j) = pack B p + pack B q := by
  simp only [pack, add_mul, Finset.sum_add_distrib]

theorem pack_smul {N : ℕ} (B c : ℕ) (p : Fin N → ℕ) :
    pack B (fun j => c * p j) = c * pack B p := by
  simp only [pack, Finset.mul_sum, mul_assoc]

/-- Each listed pair gives a row index and a nonnegative multiplier. Repeated rows are allowed. -/
theorem weighted_rows_pack {ι : Type*} {N : ℕ} (B : ℕ) (a : ι → Fin N → ℕ)
    (rows : List (ι × ℕ)) :
    (rows.map (fun r => r.2 * pack B (a r.1))).sum =
      pack B (fun j => (rows.map (fun r => r.2 * a r.1 j)).sum) := by
  induction rows with
  | nil => simp [pack]
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, pack_add, pack_smul, ih]

end Erdos66Certificates.SparsePack

#print axioms Erdos66Certificates.SparsePack.pack_digit
#print axioms Erdos66Certificates.SparsePack.pack_digits_injective
#print axioms Erdos66Certificates.SparsePack.weighted_rows_pack
