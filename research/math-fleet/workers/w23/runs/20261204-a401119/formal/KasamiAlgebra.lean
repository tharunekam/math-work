import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Gold
import Mathlib

namespace MathFleet.W23.A401119

/- Algebraic Kasami reduction for the canonical oeis-a401119 target.
The target is attributed to @max-otc. The derivative identity and the exact
fiber at one are classical; see Doreen Hertel, A Note on the Kasami Power
Function, Cryptology ePrint 2005/436. This module proves a lower bound only. -/

def kasamiExponent (k : ℕ) : ℕ :=
  2 ^ (2 * k) - 2 ^ k + 1

theorem kasami_exponent_positive (k : ℕ) : 0 < kasamiExponent k := by
  unfold kasamiExponent
  omega

theorem kasami_exponent_add (k : ℕ) :
    kasamiExponent k + 2 ^ k = 2 ^ (2 * k) + 1 := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2 * k)
  unfold kasamiExponent
  omega

variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_derivative_mul_identity (k : ℕ) (x : K) :
    ((x + 1) ^ kasamiExponent k + x ^ kasamiExponent k + 1) *
        (x * (x + 1)) ^ (2 ^ k) =
      (x ^ (2 ^ k) + x) ^ (2 ^ k + 1) := by
  have htwice : (x ^ (2 ^ k)) ^ (2 ^ k) = x ^ (2 ^ (2 * k)) := by
    rw [← pow_mul, ← pow_add, ← two_mul]
  calc
    ((x + 1) ^ kasamiExponent k + x ^ kasamiExponent k + 1) *
        (x * (x + 1)) ^ (2 ^ k) =
      (x + 1) ^ (kasamiExponent k + 2 ^ k) * x ^ (2 ^ k) +
        x ^ (kasamiExponent k + 2 ^ k) * (x + 1) ^ (2 ^ k) +
        x ^ (2 ^ k) * (x + 1) ^ (2 ^ k) := by
      rw [mul_pow, pow_add (x + 1) (kasamiExponent k) (2 ^ k),
        pow_add x (kasamiExponent k) (2 ^ k)]
      ring
    _ = (x + 1) ^ (2 ^ (2 * k) + 1) * x ^ (2 ^ k) +
        x ^ (2 ^ (2 * k) + 1) * (x + 1) ^ (2 ^ k) +
        x ^ (2 ^ k) * (x + 1) ^ (2 ^ k) := by
      rw [kasami_exponent_add]
    _ = ((x ^ (2 ^ (2 * k)) + 1) * (x + 1)) * x ^ (2 ^ k) +
        (x ^ (2 ^ (2 * k)) * x) * (x ^ (2 ^ k) + 1) +
        x ^ (2 ^ k) * (x ^ (2 ^ k) + 1) := by
      rw [pow_succ, pow_succ,
        add_pow_char_pow x 1 2 (2 * k), one_pow,
        add_pow_char_pow x 1 2 k, one_pow]
    _ = (x ^ (2 ^ (2 * k)) * x * x ^ (2 ^ k) +
          x ^ (2 ^ (2 * k)) * x * x ^ (2 ^ k)) +
        (x ^ (2 ^ k) + x ^ (2 ^ k)) +
        (x ^ (2 ^ (2 * k)) + x ^ (2 ^ k)) * (x ^ (2 ^ k) + x) := by ring
    _ = (x ^ (2 ^ (2 * k)) + x ^ (2 ^ k)) * (x ^ (2 ^ k) + x) := by
      simp only [CharTwo.add_self_eq_zero, zero_add]
    _ = (x ^ (2 ^ k) + x) ^ (2 ^ k + 1) := by
      rw [pow_succ, add_pow_char_pow, htwice]

theorem kasami_derivative_one_iff (k : ℕ) (x : K) :
    (x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1 ↔
      x ^ (2 ^ k) = x := by
  have hd : kasamiExponent k ≠ 0 := Nat.ne_of_gt (kasami_exponent_positive k)
  by_cases hx0 : x = 0
  · simp [hx0, hd]
  by_cases hx1 : x = 1
  · simp [hx1, CharTwo.add_self_eq_zero, hd]
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hden : (x * (x + 1)) ^ (2 ^ k) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hx0 hxplus)
  constructor
  · intro h
    have hid := kasami_derivative_mul_identity k x
    rw [h, CharTwo.add_self_eq_zero, zero_mul] at hid
    have hz : x ^ (2 ^ k) + x = 0 :=
      (pow_eq_zero_iff (Nat.succ_ne_zero ((2 : ℕ) ^ k))).mp hid.symm
    exact CharTwo.add_eq_zero.mp hz
  · intro h
    have hid := kasami_derivative_mul_identity k x
    rw [h, CharTwo.add_self_eq_zero, zero_pow (Nat.succ_ne_zero ((2 : ℕ) ^ k))] at hid
    have hz := (mul_eq_zero.mp hid).resolve_right hden
    exact CharTwo.add_eq_zero.mp hz

theorem kasami_fiber_one_ncard {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) :
    Set.ncard {x : GaloisField 2 n |
      (x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1} = 4 := by
  have hset : {x : GaloisField 2 n |
      (x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1} =
      {x : GaloisField 2 n | goldLinear k x = 0} := by
    ext x
    change ((x + 1) ^ kasamiExponent k + x ^ kasamiExponent k = 1) ↔
      (x ^ (2 ^ k) + x = 0)
    rw [kasami_derivative_one_iff, CharTwo.add_eq_zero]
  rw [hset]
  exact gold_kernel_ncard hn hg

theorem four_le_diffUnif_kasami {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2) :
    4 ≤ OMA.S_oeis_a401119.diffUnif n (kasamiExponent k) := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨1, one_ne_zero, 1, (kasami_fiber_one_ncard hn hg).symm⟩

end MathFleet.W23.A401119
