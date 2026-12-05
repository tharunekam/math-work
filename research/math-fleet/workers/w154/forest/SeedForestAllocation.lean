import SeedForestColor
import SeedForestSuppliers

/-! Exact allocation of prime multiplicities in the two-seed divisor forest. -/

namespace SeedForestAllocation

open scoped BigOperators
open SeedForestSuppliers

/-- The external seeds have their own colors. Each internal slot belongs to the
color of the prime that owns it. -/
def slotColor (color : ℕ → Bool) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr p => color p

/-- Each simple prime has total multiplicity one in the slots of its own color
and zero in the other color. Both the supplier and its compatible coloring are
constructed from the integer balance. -/
theorem colored_allocation (P : Finset ℕ) (a e : ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p) (awayTwo : ∀ p ∈ P, p ≠ 2)
    (away53 : ∀ p ∈ P, p ≠ 53)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) :
    ∃ (supplier : ℕ → Bool ⊕ ℕ) (color : ℕ → Bool),
      (∀ q ∈ P, Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q (supplier q)) ∧
      SeedForestColor.IsColoring P supplier color ∧
      ∀ q ∈ P, ∀ b : Bool,
        (∑ s ∈ (slots P).filter (fun s => slotColor color s = b),
          (value (2 ^ a + 1) ((53 ^ e + 1) / 2) s).factorization q) =
          if color q = b then 1 else 0 := by
  classical
  obtain ⟨supplier, spec, step⟩ :=
    suppliers_of_unitary_balance P a e primes awayTwo away53 balance
  have bound : ∀ q ∈ P, q ≤ ∑ p ∈ P, p := fun q hq =>
    Finset.single_le_sum (fun p _ => Nat.zero_le p) hq
  obtain ⟨color, colors⟩ := SeedForestColor.exists_color bound step
  refine ⟨supplier, color, spec, colors, ?_⟩
  intro q hq b
  have hs := spec q hq
  have matchColor : slotColor color (supplier q) = color q := by
    cases h : supplier q with
    | inl b' => exact (colors.1 q hq b' h).symm
    | inr p => exact (colors.2 q hq p h).symm
  by_cases hb : color q = b
  · rw [if_pos hb]
    have hm : supplier q ∈ (slots P).filter (fun s => slotColor color s = b) :=
      Finset.mem_filter.mpr ⟨hs.1, matchColor.trans hb⟩
    calc
      _ = (value (2 ^ a + 1) ((53 ^ e + 1) / 2) (supplier q)).factorization q :=
        Finset.sum_eq_single_of_mem (supplier q) hm fun j hj hne =>
          hs.2.2.2 j (Finset.mem_filter.mp hj).1 hne
      _ = 1 := hs.2.1
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hslot, hcolor⟩ := Finset.mem_filter.mp hj
    apply hs.2.2.2 j hslot
    intro he
    rw [he, matchColor] at hcolor
    exact hb hcolor

/-- The exact residue test for divisibility of the first seed. -/
theorem first_seed_53_iff (a : ℕ) : 53 ∣ 2 ^ a + 1 ↔ a % 52 = 26 := by
  have period : Nat.ModEq 53 (2 ^ 52) 1 := by decide +kernel
  have reduce : Nat.ModEq 53 (2 ^ a) (2 ^ (a % 52)) := by
    have h := (period.pow (a / 52)).mul_right (2 ^ (a % 52))
    simpa only [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] using h
  have test : ∀ r : Fin 52, (53 : ℕ) ∣ 2 ^ r.val + 1 ↔ r.val = 26 := by decide +kernel
  have localTest := test ⟨a % 52, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro hd
    exact localTest.mp (Nat.modEq_zero_iff_dvd.mp ((reduce.add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((reduce.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (localTest.mpr h)))

private theorem second_raw_clear (e : ℕ) : ¬ (53 : ℕ) ∣ 53 ^ e + 1 := by
  cases e with
  | zero => decide
  | succ k =>
    intro hd
    have hp : (53 : ℕ) ∣ 53 ^ (k + 1) := ⟨53 ^ k, by rw [pow_succ, mul_comm]⟩
    have h1 : (53 : ℕ) ∣ 1 := by simpa using Nat.dvd_sub hd hp
    exact (by decide : ¬ (53 : ℕ) ∣ 1) h1

/-- Under the working hypothesis on the exponent of 2, neither normalized
seed contains 53. This includes exponent zero for the second seed. -/
theorem seeds_53_clear (a e : ℕ) (ha : ¬ 13 ∣ a) :
    (¬ (53 : ℕ) ∣ 2 ^ a + 1) ∧ (¬ (53 : ℕ) ∣ (53 ^ e + 1) / 2) := by
  constructor
  · intro hd
    have hr := (first_seed_53_iff a).mp hd
    have hs := Nat.div_add_mod a 52
    exact ha ⟨4 * (a / 52) + 2, by omega⟩
  · intro hd
    have oddPow : Odd (53 ^ e : ℕ) := (show Odd (53 : ℕ) from ⟨26, by decide⟩).pow
    obtain ⟨k, hk⟩ := oddPow
    have halfDvd : (53 ^ e + 1 : ℕ) / 2 ∣ 53 ^ e + 1 := ⟨2, by omega⟩
    exact second_raw_clear e (hd.trans halfDvd)

private theorem triple_exponent (P : Finset ℕ) (f : ℕ → ℕ) (x y q : ℕ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hf : ∀ p ∈ P, 0 < f p) :
    (x * y * ∏ p ∈ P, f p).factorization q =
      x.factorization q + y.factorization q + ∑ p ∈ P, (f p).factorization q := by
  have nz : (∏ p ∈ P, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hf p hp).ne'
  rw [Nat.factorization_mul (mul_ne_zero hx hy) nz, Finsupp.add_apply,
      Nat.factorization_mul hx hy, Finsupp.add_apply, product_exponent hf q]

/-- Every occurrence of 53 in the integer balance is supplied by an internal
slot. Their exponents therefore sum to the original repeated exponent exactly. -/
theorem internal_53_total (P : Finset ℕ) (a e : ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p) (away53 : ∀ p ∈ P, p ≠ 53) (ha : ¬ 13 ∣ a)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) :
    (∑ p ∈ P, (p + 1).factorization 53) = e := by
  have prime53 : Nat.Prime 53 := by decide
  have clearTwo : ¬ (53 : ℕ) ∣ 2 ^ (a + 1) := fun hd =>
    (by decide : (53 : ℕ) ≠ 2)
      ((Nat.prime_dvd_prime_iff_eq prime53 Nat.prime_two).mp (prime53.dvd_of_dvd_pow hd))
  have clearSum : (∑ p ∈ P, p.factorization 53) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact away53 p hp ((Nat.prime_dvd_prime_iff_eq prime53 (primes p hp)).mp hd).symm
  have left := triple_exponent P (fun p => p + 1) (2 ^ a + 1) (53 ^ e + 1) 53
    (by positivity) (by positivity) (fun p _ => Nat.succ_pos p)
  have right := triple_exponent P id (2 ^ (a + 1)) (53 ^ e) 53
    (by positivity) (by positivity) (fun p hp => (primes p hp).pos)
  simp only [id_eq] at right
  simp only [Nat.factorization_eq_zero_of_not_dvd (seeds_53_clear a e ha).1,
    Nat.factorization_eq_zero_of_not_dvd (second_raw_clear e), zero_add] at left
  simp only [Nat.factorization_eq_zero_of_not_dvd clearTwo, Nat.factorization_pow_self prime53,
    clearSum, zero_add, add_zero] at right
  exact left.symm.trans ((congrArg (fun n : ℕ => n.factorization 53) balance).trans right)

end SeedForestAllocation
