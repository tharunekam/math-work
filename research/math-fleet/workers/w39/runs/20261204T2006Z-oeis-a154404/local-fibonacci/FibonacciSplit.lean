import Mathlib

/-!
# Fibonacci translates over split primes

Two distinct characteristic roots which are L-th powers in the prime field force a
return period dividing (p - 1) / L. This bounds all translates by a finite set
of shifts simultaneously. The conclusion concerns every index, including zero.
-/

namespace W39.FibonacciSplit

theorem scaled_binet {K : Type*} [Field K] {a b : K}
    (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1) :
    ∀ n : ℕ, (a - b) * (Nat.fib n : K) = a ^ n - b ^ n := by
  refine Nat.twoStepInduction ?_ ?_ ?_
  · simp
  · simp
  · intro n hn hn'
    calc
      (a - b) * (Nat.fib (n + 2) : K)
          = (a - b) * (Nat.fib n : K) + (a - b) * (Nat.fib (n + 1) : K) := by
              rw [Nat.fib_add_two, Nat.cast_add, mul_add]
      _ = (a ^ n - b ^ n) + (a ^ (n + 1) - b ^ (n + 1)) := by rw [hn, hn']
      _ = a ^ (n + 2) - b ^ (n + 2) := by
              rw [pow_add a n 2, pow_add b n 2, ha, hb, pow_succ a n, pow_succ b n]
              ring

theorem fib_mod_of_root_period {K : Type*} [Field K] {a b : K} {D : ℕ}
    (hab : a ≠ b) (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1)
    (har : a ^ D = 1) (hbr : b ^ D = 1) (n : ℕ) :
    (Nat.fib n : K) = (Nat.fib (n % D) : K) := by
  have red (x : K) (hx : x ^ D = 1) : x ^ n = x ^ (n % D) := by
    calc
      x ^ n = x ^ (n % D + D * (n / D)) := congrArg (x ^ ·) (Nat.mod_add_div n D).symm
      _ = x ^ (n % D) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  rw [scaled_binet ha hb n, scaled_binet ha hb (n % D), red a har, red b hbr]

theorem translated_image_of_power_roots {p L D : ℕ} [Fact p.Prime]
    (hD : 0 < D) (hLD : L * D = p - 1) (u v : ZMod p)
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ^ L ≠ v ^ L)
    (ha : (u ^ L) ^ 2 = u ^ L + 1) (hb : (v ^ L) ^ 2 = v ^ L + 1)
    (S : Finset (ZMod p)) :
    ∃ A : Finset (ZMod p), A.card ≤ S.card * D ∧
      ∀ c ∈ S, ∀ n : ℕ, c + (Nat.fib n : ZMod p) ∈ A := by
  classical
  have power (x : ZMod p) (hx : x ≠ 0) : (x ^ L) ^ D = 1 := by
    rw [← pow_mul, hLD, ZMod.pow_card_sub_one_eq_one hx]
  let prod := S.product (Finset.range D)
  let addFib : ZMod p × ℕ → ZMod p := fun z => z.1 + (Nat.fib z.2 : ZMod p)
  refine ⟨prod.image addFib, ?_, ?_⟩
  · calc
      _ ≤ prod.card := Finset.card_image_le
      _ = S.card * D := by simp [prod]
  · intro c hc n
    refine Finset.mem_image.mpr ⟨(c, n % D), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr (Nat.mod_lt n hD)⟩
    · change c + (Nat.fib (n % D) : ZMod p) = c + (Nat.fib n : ZMod p)
      rw [← fib_mod_of_root_period hne ha hb (power u hu) (power v hv) n]

end W39.FibonacciSplit

#print axioms W39.FibonacciSplit.translated_image_of_power_roots
