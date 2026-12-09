import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13QuadraticFiniteWindow

theorem factor165 (p : ℤ) :
    76388*p^2+52-165 = 113*(26*p-1)*(26*p+1) := by ring

theorem card_monotone {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    a.divisors.card ≤ b.divisors.card := by
  apply Finset.card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans h, hb⟩

theorem card_core : (57*521*523*557*569 : ℕ).divisors.card = 64 := by
  have h1 : Nat.Coprime 57 521 := by decide
  have h2 : Nat.Coprime (57*521) 523 := by decide
  have h3 : Nat.Coprime (57*521*523) 557 := by decide
  have h4 : Nat.Coprime (57*521*523*557) 569 := by decide
  rw [h4.card_divisors_mul, h3.card_divisors_mul, h2.card_divisors_mul, h1.card_divisors_mul]
  have h57 : (57 : ℕ).divisors.card = 4 := by decide
  have h521 : (521 : ℕ).divisors.card = 2 := by decide
  have h523 : (523 : ℕ).divisors.card = 2 := by decide
  have h557 : (557 : ℕ).divisors.card = 2 := by decide
  have h569 : (569 : ℕ).divisors.card = 2 := by decide
  rw [h57,h521,h523,h557,h569]

theorem residue_roots :
    (76388*12^2+1 : ℕ) % 521 = 0 ∧
    (76388*222^2+1 : ℕ) % 523 = 0 ∧
    (76388*157^2+1 : ℕ) % 557 = 0 ∧
    (76388*2^2+1 : ℕ) % 569 = 0 := by decide

theorem immediate_successor {p : ℕ}
    (h : (57*521*523*557*569 : ℕ) ∣ 76388*p^2+1) :
    let r := 76388*p^2
    let n := r+52
    r+1 < n ∧ n+2 < r+1+(r+1).divisors.card := by
  have hnz : 76388*p^2+1 ≠ 0 := by omega
  have hl := card_monotone h hnz
  rw [card_core] at hl
  dsimp
  omega

#print axioms factor165
#print axioms card_monotone
#print axioms card_core
#print axioms residue_roots
#print axioms immediate_successor
end W13QuadraticFiniteWindow
