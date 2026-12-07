import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! W13 support draft; no Lean kernel check yet. -/
namespace W13MultiLayer

theorem two_le_card {a : ℕ} (ha : 1 < a) : 2 ≤ a.divisors.card := by
  classical
  have hs : ({1,a} : Finset ℕ) ⊆ a.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hcard := Finset.card_le_card hs
  have hne : (1:ℕ) ≠ a := by omega
  simpa [hne] using hcard

theorem card_mono_dvd {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) :
    a.divisors.card ≤ b.divisors.card := by
  apply Finset.card_le_card
  intro x hx
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hx).1 hd,hb⟩

theorem four_factor_lower {u v w z Q : ℕ}
    (hu : 1 < u) (hv : 1 < v) (hw : 1 < w) (hz : 1 < z)
    (hc1 : u.Coprime v) (hc2 : (u*v).Coprime w)
    (hc3 : (u*v*w).Coprime z)
    (hQ : Q ≠ 0) (hd : u*v*w*z ∣ Q) :
    16 ≤ Q.divisors.card := by
  have h1 := two_le_card hu
  have h2 := two_le_card hv
  have h3 := two_le_card hw
  have h4 := two_le_card hz
  have hprod : 16 ≤ (u*v*w*z).divisors.card := by
    rw [hc3.card_divisors_mul, hc2.card_divisors_mul, hc1.card_divisors_mul]
    calc
      16 = 2*2*2*2 := by decide
      _ ≤ u.divisors.card*v.divisors.card*w.divisors.card*z.divisors.card := by
        gcongr
  exact hprod.trans (card_mono_dvd hQ hd)

theorem four_factor_budget {A Q m n j : ℕ}
    (hc : A.Coprime Q) (hm : m = A*Q) (hn : n = m+j)
    (hq : 16 ≤ Q.divisors.card) (hb : j+2 < 16*A.divisors.card) :
    n+2 < m+m.divisors.card := by
  have hmul : m.divisors.card = A.divisors.card*Q.divisors.card := by
    rw [hm, hc.card_divisors_mul]
  have hle := Nat.mul_le_mul_left A.divisors.card hq
  rw [Nat.mul_comm A.divisors.card 16] at hle
  omega

#print axioms two_le_card
#print axioms card_mono_dvd
#print axioms four_factor_lower
#print axioms four_factor_budget
end W13MultiLayer
