module

public import Mathlib.Data.Nat.Fib.Basic

public section

namespace A154258.Gap

/-- Consecutive Fibonacci numbers bracket every Fibonacci square exactly. -/
theorem square_brackets (a : ℕ) :
    Nat.fib (a + 2) ^ 2 = Nat.fib (2 * a + 2) + Nat.fib a ^ 2 ∧
    Nat.fib (2 * a + 3) = Nat.fib (a + 2) ^ 2 + Nat.fib (a + 1) ^ 2 := by
  constructor
  · rw [Nat.fib_two_mul_add_two, Nat.fib_add_two]
    ring
  · simpa only [show 2 * (a + 1) + 1 = 2 * a + 3 by omega] using Nat.fib_two_mul_add_one (a + 1)

/-- The smaller-to-larger ratio between the two families is at most 8/9.
On the upper side of the bracket the sharper bound is 4/5. -/
theorem cross_family_gap {s t : ℕ} (ht : 3 ≤ t) :
    9 * Nat.fib s ≤ 8 * Nat.fib t ^ 2 ∨ 5 * Nat.fib t ^ 2 ≤ 4 * Nat.fib s := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, t = a + 3 := ⟨t - 3, by omega⟩
  have ⟨hlo, hhi⟩ := square_brackets (a + 1)
  have hrec := @Nat.fib_add_two a
  have hrec' := @Nat.fib_add_two (a + 1)
  have hmono := @Nat.fib_le_fib_succ a
  simp only [show a + 1 + 2 = a + 3 by omega, show a + 1 + 1 = a + 2 by omega] at hlo hhi hrec'
  have hthree : Nat.fib (a + 3) ≤ 3 * Nat.fib (a + 1) := by omega
  have htwo : Nat.fib (a + 3) ≤ 2 * Nat.fib (a + 2) := by omega
  have h3 := Nat.pow_le_pow_left hthree 2
  have h2 := Nat.pow_le_pow_left htwo 2
  rw [mul_pow] at h3 h2
  by_cases h : s ≤ 2 * (a + 1) + 2
  · left
    have := Nat.fib_mono h
    omega
  · right
    have := Nat.fib_mono (show 2 * (a + 1) + 3 ≤ s by omega)
    omega

/-- This pair attains the uniform lower separation ratio 9/8. -/
theorem cross_family_sharp : 9 * Nat.fib 6 = 8 * Nat.fib 4 ^ 2 := by decide

/-- The value records whether a Fibonacci term is squared, along with its index. -/
def value (x : Bool × ℕ) : ℕ :=
  if x.1 then Nat.fib x.2 ^ 2 else Nat.fib x.2

private theorem single_gap {i j : ℕ} (hi : 3 ≤ i) (hij : i < j) :
    9 * Nat.fib i ≤ 8 * Nat.fib j := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = a + 2 := ⟨i - 2, by omega⟩
  have hrec := @Nat.fib_add_two a
  have hrec' := @Nat.fib_add_two (a + 1)
  have hmono := @Nat.fib_le_fib_succ a
  have h := Nat.fib_mono (show a + 3 ≤ j by omega)
  simp only [show a + 1 + 2 = a + 3 by omega, show a + 1 + 1 = a + 2 by omega] at hrec'
  omega

private theorem same_family_gap (e : Bool) {i j : ℕ} (hi : 3 ≤ i) (hij : i < j) :
    9 * value (e,i) ≤ 8 * value (e,j) := by
  have h := single_gap hi hij
  have hmono := Nat.fib_mono hij.le
  cases e with
  | false => exact h
  | true =>
    change 9 * Nat.fib i ^ 2 ≤ 8 * Nat.fib j ^ 2
    calc
      _ = (9 * Nat.fib i) * Nat.fib i := by ring
      _ ≤ (8 * Nat.fib j) * Nat.fib j := Nat.mul_le_mul h hmono
      _ = _ := by ring

/-- All distinct indexed terms from either family obey the same sharp gap. -/
theorem labeled_gap {x y : Bool × ℕ} (hx : 3 ≤ x.2) (hy : 3 ≤ y.2) (hne : x ≠ y) :
    9 * value x ≤ 8 * value y ∨ 9 * value y ≤ 8 * value x := by
  obtain ⟨e,i⟩ := x
  obtain ⟨e',j⟩ := y
  change 3 ≤ i at hx
  change 3 ≤ j at hy
  by_cases he : e = e'
  · subst e'
    rcases lt_trichotomy i j with hij | hij | hji
    · exact Or.inl (same_family_gap e hx hij)
    · exact False.elim (hne (by rw [hij]))
    · exact Or.inr (same_family_gap e hy hji)
  · cases e <;> cases e'
    · exact False.elim (he rfl)
    · change 9 * Nat.fib i ≤ 8 * Nat.fib j ^ 2 ∨ 9 * Nat.fib j ^ 2 ≤ 8 * Nat.fib i
      rcases cross_family_gap (s := i) hy with h | h <;> omega
    · change 9 * Nat.fib i ^ 2 ≤ 8 * Nat.fib j ∨ 9 * Nat.fib j ≤ 8 * Nat.fib i ^ 2
      rcases cross_family_gap (s := j) hx with h | h <;> omega
    · exact False.elim (he rfl)

/-- A sum in the interval [h,9h/8) determines its indexed dominant term h. -/
theorem decode_dominant {x y : Bool × ℕ} {n : ℕ} (hx : 3 ≤ x.2) (hy : 3 ≤ y.2)
    (hxn : value x ≤ n) (hyn : value y ≤ n)
    (hnx : 8*n < 9*value x) (hny : 8*n < 9*value y) : x = y := by
  by_contra hne
  rcases labeled_gap hx hy hne with h | h <;> omega

/-- For two separated triples, equality of the represented integer recovers
each labeled term and the prime remainder. The remainder may vary between triples. -/
theorem separated_triples_injective {x y x' y' : Bool × ℕ} {p q : ℕ}
    (hx : 3 ≤ x.2) (hy : 3 ≤ y.2) (hx' : 3 ≤ x'.2) (hy' : 3 ≤ y'.2)
    (hmajor : 8 * (value y + p) < value x)
    (hmajor' : 8 * (value y' + q) < value x')
    (hminor : 8 * p < value y) (hminor' : 8 * q < value y')
    (he : value x + value y + p = value x' + value y' + q) :
    x = x' ∧ y = y' ∧ p = q := by
  have he1 : x = x' := decode_dominant (n := value x + value y + p) hx hx'
    (by omega) (by omega) (by omega) (by omega)
  subst x'
  have he2 : y = y' := decode_dominant (n := value y + p) hy hy'
    (by omega) (by omega) (by omega) (by omega)
  subst y'
  exact ⟨rfl,rfl,by omega⟩

end A154258.Gap

#print axioms A154258.Gap.square_brackets
#print axioms A154258.Gap.cross_family_gap
#print axioms A154258.Gap.labeled_gap
#print axioms A154258.Gap.separated_triples_injective
