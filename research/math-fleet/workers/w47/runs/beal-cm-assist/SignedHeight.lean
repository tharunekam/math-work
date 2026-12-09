import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace BealFiveThree

/-- The five-adic fourth power of the right-hand base cannot be trivial in
the two residue classes of the registered primitive signed branch. -/
theorem right_fourth_nontrivial {p : ℕ} {X Y Z : ℤ}
    (eqn : X^5 + Y^3 = Z^p) (divX : (3125 : ℤ) ∣ X^5)
    (classes : Y^4 % 25 = 11 ∨ Y^4 % 25 = 21) : Z^4 % 25 ≠ 1 := by
  intro trivial
  have div25 : (25 : ℤ) ∣ X^5 := dvd_trans (by decide : (25:ℤ) ∣ 3125) divX
  have cub : Y^3 ≡ Z^p [ZMOD 25] := by
    have congr := div25.modEq_zero_int.add_right (Y^3)
    rw [eqn, zero_add] at congr
    exact congr.symm
  have zfour : Z^4 ≡ 1 [ZMOD 25] := trivial
  have fourth : (Y^4)^3 ≡ 1 [ZMOD 25] := by
    have h := cub.pow 4
    have hy : (Y^3)^4 = (Y^4)^3 := by ring
    have hz : (Z^p)^4 = (Z^4)^p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm p 4]
    rw [hy, hz] at h
    simpa using h.trans (zfour.pow p)
  rcases classes with cl | cl
  · have h : Y^4 ≡ 11 [ZMOD 25] := cl
    exact (by decide : ¬ ((11:ℤ)^3 ≡ 1 [ZMOD 25])) ((h.pow 3).symm.trans fourth)
  · have h : Y^4 ≡ 21 [ZMOD 25] := cl
    exact (by decide : ¬ ((21:ℤ)^3 ≡ 1 [ZMOD 25])) ((h.pow 3).symm.trans fourth)

private theorem fourth_for_small_unit {Z : ℤ} (size : |Z| < 11)
    (z3 : ¬ (3:ℤ) ∣ Z) (z5 : ¬ (5:ℤ) ∣ Z) (zodd : Z % 2 = 1) :
    Z^4 % 25 = 1 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp size
  interval_cases Z <;> norm_num at *

theorem eleven_le_base {p : ℕ} {X Y Z : ℤ} (eqn : X^5+Y^3=Z^p)
    (divX : (3125:ℤ) ∣ X^5) (classes : Y^4 % 25 = 11 ∨ Y^4 % 25 = 21)
    (z3 : ¬ (3:ℤ) ∣ Z) (z5 : ¬ (5:ℤ) ∣ Z) (zodd : Z % 2 = 1) : 11 ≤ |Z| := by
  by_contra! small
  exact right_fourth_nontrivial eqn divX classes (fourth_for_small_unit small z3 z5 zodd)

theorem exponential_height {p : ℕ} {X Y Z : ℤ} (eqn : X^5+Y^3=Z^p)
    (divX : (3125:ℤ) ∣ X^5) (classes : Y^4 % 25 = 11 ∨ Y^4 % 25 = 21)
    (z3 : ¬ (3:ℤ) ∣ Z) (z5 : ¬ (5:ℤ) ∣ Z) (zodd : Z % 2 = 1) :
    (11:ℤ)^p ≤ |X|^5+|Y|^3 := by
  calc
    (11:ℤ)^p ≤ |Z|^p := pow_le_pow_left₀ (by decide) (eleven_le_base eqn divX classes z3 z5 zodd) _
    _ = |X^5 + Y^3| := by rw [eqn, abs_pow]
    _ ≤ |X^5| + |Y^3| := abs_add_le (X^5) (Y^3)
    _ = |X|^5 + |Y|^3 := by
      congr 1 <;> first | exact abs_pow _ _ | exact (abs_pow _ _).symm | norm_num [abs_pow]

/-- Every triple satisfying the signed branch has an input of at least this size. -/
theorem minimum_height {p : ℕ} {X Y Z : ℤ} (hp : 113 ≤ p) (eqn : X^5+Y^3=Z^p)
    (divX : (3125:ℤ) ∣ X^5) (classes : Y^4 % 25 = 11 ∨ Y^4 % 25 = 21)
    (z3 : ¬ (3:ℤ) ∣ Z) (z5 : ¬ (5:ℤ) ∣ Z) (zodd : Z % 2 = 1) :
    343142637114099932381971 ≤ max |X| |Y| := by
  let M : ℤ := 343142637114099932381970
  by_contra! small
  have xMax := le_max_left |X| |Y|
  have yMax := le_max_right |X| |Y|
  have hx : |X| ≤ M := by dsimp [M]; omega
  have hy : |Y| ≤ M := by dsimp [M]; omega
  have estimate : (11:ℤ)^113 ≤ M^5+M^3 := calc
    (11:ℤ)^113 ≤ 11^p := pow_le_pow_right₀ (by decide) hp
    _ ≤ |X|^5+|Y|^3 := exponential_height eqn divX classes z3 z5 zodd
    _ ≤ _ := add_le_add (pow_le_pow_left₀ (abs_nonneg X) hx 5) (pow_le_pow_left₀ (abs_nonneg Y) hy 3)
  have numeric : M^5+M^3 < (11:ℤ)^113 := by decide
  exact (not_lt_of_ge estimate) numeric

#print axioms right_fourth_nontrivial
#print axioms eleven_le_base
#print axioms exponential_height
#print axioms minimum_height
end BealFiveThree
