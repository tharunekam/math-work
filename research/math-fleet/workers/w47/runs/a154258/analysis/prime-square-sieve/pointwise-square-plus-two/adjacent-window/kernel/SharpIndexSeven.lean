import SquareCertificate

namespace SunA154258.SquareCertificate.SharpSeven

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by decide +kernel

private theorem p3 : Nat.Prime 3 := by decide +kernel

private theorem p5 : Nat.Prime 5 := by decide +kernel

private theorem p7 : Nat.Prime 7 := by decide +kernel

private theorem p13 : Nat.Prime 13 := by decide +kernel

private theorem p17 : Nat.Prime 17 := by decide +kernel

private theorem p19 : Nat.Prime 19 := by decide +kernel

private theorem p41 : Nat.Prime 41 := by decide +kernel

private theorem p137 : Nat.Prime 137 :=
  certified 137 3 8 [2, 2, 2, 17]
    ⟨p2, p2, p2, p17⟩ (by decide +kernel)

private theorem p547 : Nat.Prime 547 :=
  certified 547 2 10 [2, 3, 7, 13]
    ⟨p2, p3, p7, p13⟩ (by decide +kernel)

private theorem p823 : Nat.Prime 823 :=
  certified 823 3 10 [2, 3, 137]
    ⟨p2, p3, p137⟩ (by decide +kernel)

private theorem p1559 : Nat.Prime 1559 :=
  certified 1559 19 11 [2, 19, 41]
    ⟨p2, p19, p41⟩ (by decide +kernel)

private theorem p5471 : Nat.Prime 5471 :=
  certified 5471 7 13 [2, 5, 547]
    ⟨p2, p5, p547⟩ (by decide +kernel)

private theorem p29629 : Nat.Prime 29629 :=
  certified 29629 7 15 [2, 2, 3, 3, 823]
    ⟨p2, p2, p3, p3, p823⟩ (by decide +kernel)

private theorem p152783 : Nat.Prime 152783 :=
  certified 152783 5 18 [2, 7, 7, 1559]
    ⟨p2, p7, p7, p1559⟩ (by decide +kernel)

private theorem p355549 : Nat.Prime 355549 :=
  certified 355549 2 19 [2, 2, 3, 29629]
    ⟨p2, p2, p3, p29629⟩ (by decide +kernel)

private theorem p23342502949 : Nat.Prime 23342502949 :=
  certified 23342502949 6 35 [2, 2, 3, 5471, 355549]
    ⟨p2, p2, p3, p5471, p355549⟩ (by decide +kernel)

private def divisors : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 152783, 0, 7, 5, 0, 19, 29, 0, 5, 19, 0, 3889, 1237, 0, 117319, 109, 0, 1091, 5, 0, 29, 43, 0, 5, 31,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 41, 0, 3, 37, 0, 11, 3, 0, 13, 29, 0, 11, 23, 0, 3, 11, 0, 41, 3, 0, 31, 11, 0, 29, 89,
    0, 0, 3, 0, 2447, 3, 0, 3, 5, 0, 3, 3, 0, 3, 3, 0, 271, 3, 0, 3, 1741, 0, 3, 3, 0, 3, 3,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2447, 0, 239, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 239, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 5, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 163, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 61, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 41, 0, 3, 1289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 13, 0, 5, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 73019, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 5, 0, 3, 233, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 439, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 5, 0, 41, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 167, 0, 107, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 19, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 31, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 883, 0, 7, 1381, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 127, 0, 3, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 23, 0, 5, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 43, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 5, 0, 3, 75787, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 51607, 0, 719, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 41, 0, 3, 311, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 47, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 12517, 0, 7, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 179, 0, 7, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 5, 0, 7, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def check (i j : ℕ) : Bool :=
  let x := Nat.fastFib i
  let y := Nat.fastFib j
  let r := 23342645091 - x - y ^ 2
  let d := divisors[i * 27 + j]?.getD 0
  decide (2 ≤ i → 2 ≤ j → (i < 7 ∨ j < 7) → (x % 2 = 1 ∨ y % 2 = 1) →
    r % 2 = 1 → 1 < r → 1 < d ∧ d < r ∧ r % d = 0)

private theorem verified_table : ∀ i : Fin 52, ∀ j : Fin 27, check i.val j.val = true := by
  decide +kernel

/-- At this prime root every witness of the original Sun equation must use both indices at least seven. -/
theorem all_indices_at_least_seven (p i j : ℕ) (hp : p.Prime) (odd : Odd p)
    (hi : 1 < i) (hj : 1 < j) (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (eq : p + Nat.fib i + (Nat.fib j) ^ 2 = 152783 ^ 2 + 2) : 7 ≤ i ∧ 7 ≤ j := by
  change p + Nat.fib i + Nat.fib j ^ 2 = 23342645091 at eq
  have ib : i < 52 := by
    by_contra! bad
    have mono := Nat.fib_mono bad
    have high : 23342645091 < Nat.fib 52 := by decide +kernel
    omega
  have jb : j < 27 := by
    by_contra! bad
    have mono := Nat.pow_le_pow_left (Nat.fib_mono bad) 2
    have high : 23342645091 < Nat.fib 27 ^ 2 := by decide +kernel
    omega
  by_contra bad
  have small : i < 7 ∨ j < 7 := by omega
  have chk := verified_table ⟨i, ib⟩ ⟨j, jb⟩
  simp only [check, decide_eq_true_eq, Nat.fastFib_eq] at chk
  have ep : 23342645091 - Nat.fib i - Nat.fib j ^ 2 = p := by omega
  rw [ep] at chk
  obtain ⟨lo, lt, divides⟩ := chk hi hj small (eligible.imp Nat.odd_iff.mp Nat.odd_iff.mp)
    (Nat.odd_iff.mp odd) hp.one_lt
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero divides) with one | same <;> omega

/-- The bound is attained by the odd prime 23,342,502,949 and the index pair (7,14). -/
theorem attained : Nat.Prime 152783 ∧ Nat.Prime 23342502949 ∧ Odd (23342502949 : ℕ) ∧
    Odd (Nat.fib 7) ∧ 23342502949 + Nat.fib 7 + Nat.fib 14 ^ 2 = (152783 : ℕ) ^ 2 + 2 := by
  refine ⟨p152783, p23342502949, ⟨11671251474, rfl⟩, ⟨6, rfl⟩, ?_⟩
  decide +kernel

#print axioms all_indices_at_least_seven
#print axioms attained
end SunA154258.SquareCertificate.SharpSeven
