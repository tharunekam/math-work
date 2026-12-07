import CoprimeRoughPairs
import FibonacciTwoAdic

namespace SunA154258.GrowingSquareMenu
open SunA154258.FibonacciTwoAdic

/-- A multiple of each positive period with a prescribed parity of its 2-adic exponent. -/
private theorem period_multiple (L floor parity : ℕ) (hp : 0 < L) :
    ∃ z j k : ℕ, floor ≤ z ∧ 0 < k ∧
      12 * 2 ^ (2 * z + parity) * (2 * j + 1) = k * L := by
  obtain ⟨b, u, ⟨j, hj⟩, fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hp)
  refine ⟨floor + b, j, 12 * 2 ^ (2 * floor + b + parity), by omega, by positivity, ?_⟩
  rw [fac, hj, show 2 * (floor + b) + parity = (2 * floor + b + parity) + b by omega,
    pow_add (2 : ℕ) (2 * floor + b + parity) b]
  ring

private theorem powered_nonsquare (e v : ℕ) (he : Odd e) :
    ¬ ∃ a : ℕ, 2 ^ e * (2 * v + 1) = a ^ 2 := by
  apply nonsquare_of_odd_valuation
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
  exact he

private theorem odd_of_form {x e v : ℕ} (h : x = 1 + 2 ^ (e + 3) * (2 * v + 1)) : Odd x := by
  refine ⟨2 ^ (e + 2) * (2 * v + 1), ?_⟩
  rw [h, pow_succ (2 : ℕ) (e + 2)]
  ring

private theorem squared_shift {y e v : ℕ} (h : y = 1 + 2 ^ (e + 3) * (2 * v + 1)) :
    ∃ u : ℕ, y ^ 2 - 1 = 2 ^ (e + 4) * (2 * u + 1) := by
  refine ⟨v + 2 * 2 ^ e * (2 * v + 1) ^ 2, ?_⟩
  have eq : y ^ 2 = 1 + 2 ^ (e + 4) * (2 * (v + 2 * 2 ^ e * (2 * v + 1) ^ 2) + 1) := by
    rw [h, pow_add (2 : ℕ) e 3, pow_add (2 : ℕ) e 4]
    ring
  rw [eq, Nat.add_sub_cancel_left]

private theorem nonsquare_sum {D x e f u v : ℕ} (first : x = 2 ^ (f + 3) * (2 * v + 1))
    (second : D = 2 ^ (e + 4) * (2 * u + 1)) (larger : e + 2 ≤ f) (he : Odd e) :
    ¬ ∃ a : ℕ, x + D = a ^ 2 := by
  let g := f - (e + 2)
  have eg : f + 3 = (e + 4) + (g + 1) := by dsimp [g]; omega
  have eq : x + D = 2 ^ (e + 4) * (2 * (u + 2 ^ g * (2 * v + 1)) + 1) := by
    rw [first, second, eg, pow_add (2 : ℕ) (e + 4) (g + 1), pow_succ (2 : ℕ) g]
    ring
  rw [eq]
  apply powered_nonsquare
  obtain ⟨k, hk⟩ := he
  exact ⟨k + 2, by omega⟩

/-- Both residuals are odd and coprime for every sufficiently large prime root, avoid every
prime up to B, and have nonsquare offsets in the irreducible quadratics m²-d. -/
theorem nonsquare_coprime_pairs (B : ℕ) :
    ∃ i t C : ℕ, 2 < i ∧ 2 < t ∧ Odd (Nat.fib i) ∧ Odd (Nat.fib t) ∧
      (¬ ∃ a : ℕ, Nat.fib i - 1 = a ^ 2) ∧
      (¬ ∃ a : ℕ, (Nat.fib i - 1) + (Nat.fib t ^ 2 - 1) = a ^ 2) ∧
      ∀ m : ℕ, m.Prime → C ≤ m → CoprimePairWitness B m i t := by
  let Q := (max B 2).factorial
  have : NeZero Q := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨L, hL, period⟩ := one_progression Q
  obtain ⟨z, j, k, _, _, shift⟩ := period_multiple L 0 1 hL
  let e := 2 * z + 1
  let t := 12 * 2 ^ e * (2 * j + 1) + 2
  change 12 * 2 ^ e * (2 * j + 1) = k * L at shift
  have tmod : Nat.fib t ≡ 1 [MOD Q] := by simpa only [t, shift] using period k
  obtain ⟨v, hy⟩ := odd_cofactor e j
  change Nat.fib t = _ at hy
  have ep : Odd e := ⟨z, rfl⟩
  obtain ⟨u, hD⟩ := squared_shift hy
  let D := Nat.fib t ^ 2 - 1
  change D = _ at hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have : NeZero D := ⟨Nat.ne_of_gt hDpos⟩
  obtain ⟨T, hT, period2⟩ := one_progression D
  obtain ⟨b, c, a, large, _, shift2⟩ := period_multiple T (e + 4) 0 hT
  let f := 2 * b + 0
  let i := 12 * 2 ^ f * (2 * c + 1) + 2
  change 12 * 2 ^ f * (2 * c + 1) = a * T at shift2
  have imod : Nat.fib i ≡ 1 [MOD D] := by simpa only [i, shift2] using period2 a
  obtain ⟨w, hx⟩ := odd_cofactor f c
  change Nat.fib i = _ at hx
  have xform : Nat.fib i - 1 = 2 ^ (f + 3) * (2 * w + 1) := by rw [hx, Nat.add_sub_cancel_left]
  have fLarge : e + 2 ≤ f := by dsimp [f]; omega
  have ti : 2 < t := Nat.add_lt_add_right (by positivity : 0 < 12 * 2 ^ e * (2 * j + 1)) 2
  have ii : 2 < i := Nat.add_lt_add_right (by positivity : 0 < 12 * 2 ^ f * (2 * c + 1)) 2
  have xlarge : 1 < Nat.fib i := by rw [hx]; exact Nat.lt_add_of_pos_right (by positivity)
  have ylarge : 1 < Nat.fib t := by rw [hy]; exact Nat.lt_add_of_pos_right (by positivity)
  refine ⟨i, t, Nat.fib i + Nat.fib t ^ 2, ii, ti, odd_of_form hx, odd_of_form hy, ?_,
    nonsquare_sum xform hD fLarge ep, ?_⟩
  · rw [xform]
    exact powered_nonsquare _ _ ⟨b + 1, by dsimp [f]; omega⟩
  · intro m hm size
    obtain ⟨lo, lt, hi, er, es, cop, small⟩ := pair_of_periods hm xlarge ylarge size tmod imod
    exact ⟨lo, lt, hi, er, es, cop, fun q hq bound => small q hq (Nat.dvd_factorial hq.pos bound)⟩

#print axioms nonsquare_coprime_pairs
end SunA154258.GrowingSquareMenu
