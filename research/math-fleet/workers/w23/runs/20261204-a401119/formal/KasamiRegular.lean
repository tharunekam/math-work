import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Gold
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

variable {K : Type*} [Field K] [CharP K 2]

theorem gold_scaled_derivative (j : ℕ) (x r : K) :
    (x + r) ^ (2 ^ j + 1) + x ^ (2 ^ j + 1) =
      x ^ (2 ^ j) * r + r ^ (2 ^ j) * x + r ^ (2 ^ j) * r := by
  simp only [pow_succ, add_pow_char_pow]
  calc
    _ = (x ^ (2 ^ j) * x + x ^ (2 ^ j) * x) +
        (x ^ (2 ^ j) * r + r ^ (2 ^ j) * x + r ^ (2 ^ j) * r) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

theorem gold_scaled_fixed_translation (j : ℕ) (x r c : K) (hc : c ^ (2 ^ j) = c) :
    ((x + c * r) + r) ^ (2 ^ j + 1) + (x + c * r) ^ (2 ^ j + 1) =
      (x + r) ^ (2 ^ j + 1) + x ^ (2 ^ j + 1) := by
  rw [gold_scaled_derivative, gold_scaled_derivative, add_pow_char_pow, mul_pow, hc]
  calc
    _ = (c * r ^ (2 ^ j) * r + c * r ^ (2 ^ j) * r) +
        (x ^ (2 ^ j) * r + r ^ (2 ^ j) * x + r ^ (2 ^ j) * r) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

theorem kasami_normalized_nonempty_ncard {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n / 2)) (b : GaloisField 2 n)
    (hex : (differenceFiber (kasamiExponent k) 1 b).Nonempty) :
    (differenceFiber (kasamiExponent k) 1 b).ncard = 4 := by
  classical
  apply le_antisymm
  · exact (ncard_differenceFiber_le_diffUnif n (kasamiExponent k) 1 b one_ne_zero).trans
      (diffUnif_kasami_of_gcd_two hn hg ho).le
  obtain ⟨x, hx⟩ := hex
  obtain ⟨root, hroot⟩ := gold_power_preimage hn hg ho
  have hinj : Function.Injective (fun y : GaloisField 2 n => y ^ (2 ^ k + 1)) :=
    Finite.injective_iff_surjective.mpr (fun y => ⟨root y, hroot y⟩)
  let u := root x
  let r := u + root (x + 1)
  have hun : u + r = root (x + 1) := by
    change u + (u + root (x + 1)) = root (x + 1)
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hux : u ^ (2 ^ k + 1) = x := hroot x
  have hpair : (u + r) ^ (2 ^ k + 1) + u ^ (2 ^ k + 1) = 1 := by
    rw [hun, hroot, hux, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have hr : r ≠ 0 := by
    intro h
    rw [h, add_zero, CharTwo.add_self_eq_zero] at hpair
    exact zero_ne_one hpair
  have hval : (u + r) ^ ((2 ^ k) ^ 3 + 1) + u ^ ((2 ^ k) ^ 3 + 1) = b := by
    rw [← kasami_graph_image, ← kasami_graph_image, hun, hroot, hux]
    exact hx
  rw [← gold_kernel_ncard hn hg]
  apply Set.ncard_le_ncard_of_injOn (fun c : GaloisField 2 n => (u + c * r) ^ (2 ^ k + 1))
  · intro c hc
    have hfix : c ^ (2 ^ k) = c := CharTwo.add_eq_zero.mp hc
    have hfix3 : c ^ (2 ^ (k * 3)) = c := by
      rw [pow_mul, show (2 ^ k) ^ 3 = 2 ^ k * 2 ^ k * 2 ^ k by ring, pow_mul, pow_mul]
      rw [hfix, hfix, hfix]
    have hdom := (gold_scaled_fixed_translation k u r c hfix).trans hpair
    have hshift : (u + c * r) ^ (2 ^ k + 1) + 1 =
        ((u + c * r) + r) ^ (2 ^ k + 1) := by
      rw [← hdom, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    change ((u + c * r) ^ (2 ^ k + 1) + 1) ^ kasamiExponent k +
      ((u + c * r) ^ (2 ^ k + 1)) ^ kasamiExponent k = b
    rw [hshift, kasami_graph_image, kasami_graph_image]
    have ht := gold_scaled_fixed_translation (k * 3) u r c hfix3
    rw [pow_mul] at ht
    exact ht.trans hval
  · intro c _ d _ he
    exact mul_right_cancel₀ hr (add_left_cancel (hinj he))

theorem kasami_normalized_fiber_zero_or_four {n k : ℕ} (hn : 2 ≤ n)
    (hg : Nat.gcd n k = 2) (ho : Odd (n / 2)) (b : GaloisField 2 n) :
    (differenceFiber (kasamiExponent k) 1 b).ncard = 0 ∨
      (differenceFiber (kasamiExponent k) 1 b).ncard = 4 := by
  by_cases h : (differenceFiber (kasamiExponent k) 1 b).Nonempty
  · exact Or.inr (kasami_normalized_nonempty_ncard hn hg ho b h)
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]

end MathFleet.W23.A401119
