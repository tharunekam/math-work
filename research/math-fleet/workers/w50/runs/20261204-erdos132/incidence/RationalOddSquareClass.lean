import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace Erdos132.RationalOddSquareClass

/-- A positive odd denominator unit and an odd numerator unit times twice a rational square. -/
def Represents (q : ℚ) : Prop :=
  ∃ u v : ℤ, ∃ t : ℚ, 0 < 2*u+1 ∧
    (2*(u : ℚ)+1)*q = 2*(2*(v : ℚ)+1)*t^2

private theorem odd_part (z : ℤ) (nz : z ≠ 0) :
    ∃ a : ℤ, z = (2 : ℤ)^(padicValInt 2 z)*(2*a+1) := by
  obtain ⟨b, eq⟩ := padicValInt_dvd (p := 2) z
  have nd : ¬(2 : ℤ) ∣ b := by
    rintro ⟨m, hm⟩
    have bad : (2 : ℤ)^(padicValInt 2 z + 1) ∣ z := by
      refine ⟨m, ?_⟩
      calc
        z = (2 : ℤ)^(padicValInt 2 z)*b := eq
        _ = _ := by rw [hm, pow_succ]; ring
    have h := (padicValInt_dvd_iff (p := 2) (padicValInt 2 z+1) z).mp bad
    omega
  refine ⟨b/2, ?_⟩
  have odd : b = 2*(b/2)+1 := by omega
  calc
    z = (2 : ℤ)^(padicValInt 2 z)*b := eq
    _ = _ := congrArg (fun t : ℤ => (2 : ℤ)^(padicValInt 2 z)*t) odd

private theorem rational_unit_value (u : ℤ) : padicValRat 2 (2*(u : ℚ)+1) = 0 := by
  have coeff : ((2*u+1 : ℤ) : ℚ) = 2*(u : ℚ)+1 := by push_cast; ring
  simp only [←coeff, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by omega : ¬(2 : ℤ) ∣ 2*u+1), Nat.cast_zero]

private theorem rational_unit_ne (u : ℤ) : 2*(u : ℚ)+1 ≠ 0 := by
  have h : (2*u+1 : ℤ) ≠ 0 := by omega
  exact_mod_cast h

private theorem power_quotient (n d : ℕ) (k : ℤ) (exponent : (n : ℤ)-(d : ℤ) = 2*k+1) :
    (2 : ℚ)^n = (2 : ℚ)^d*2*((2 : ℚ)^k)^2 := by
  have e : (n : ℤ) = (d : ℤ) + (1 + (k+k)) := by omega
  calc
    (2 : ℚ)^n = (2 : ℚ)^(n : ℤ) := by simp
    _ = (2 : ℚ)^((d : ℤ) + (1 + (k+k))) := by rw [e]
    _ = _ := by
      simp only [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast, pow_two]
      ring

theorem of_odd_value {q : ℚ} (nq : q ≠ 0) (odd : Odd (padicValRat 2 q)) : Represents q := by
  obtain ⟨k, hk⟩ := odd
  let n := padicValInt 2 q.num
  let d := padicValInt 2 (q.den : ℤ)
  have exp : (n : ℤ)-(d : ℤ) = 2*k+1 := by
    simpa only [n, d, padicValInt.of_nat, padicValRat_def] using hk
  obtain ⟨a,ha⟩ := odd_part q.num (Rat.num_ne_zero.mpr nq)
  obtain ⟨b,hb⟩ := odd_part (q.den : ℤ) (by exact_mod_cast q.den_ne_zero)
  have numerator : (q.num : ℚ) = (2 : ℚ)^n*(2*(a : ℚ)+1) := by exact_mod_cast ha
  have denominator : (q.den : ℚ) = (2 : ℚ)^d*(2*(b : ℚ)+1) := by exact_mod_cast hb
  have denpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have unitpos : (0 : ℚ) < 2*(b : ℚ)+1 := by
    by_contra! small
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ 2^d by positivity) small
    rw [← denominator] at nonpos
    exact (not_le_of_gt denpos) nonpos
  refine ⟨b,a,(2 : ℚ)^k,by exact_mod_cast unitpos,?_⟩
  have clear : q*(q.den : ℚ) = (q.num : ℚ) := (eq_div_iff denpos.ne').mp q.num_div_den.symm
  rw [denominator, numerator, power_quotient n d k exp] at clear
  apply mul_left_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℚ) ≠ 0))
  linear_combination clear

theorem odd_value_of_represents {q : ℚ} (nq : q ≠ 0) (represent : Represents q) :
    Odd (padicValRat 2 q) := by
  obtain ⟨u,v,t,_,eq⟩ := represent
  have tn : t ≠ 0 := by
    rintro rfl
    have hn := mul_ne_zero (rational_unit_ne u) nq
    exact hn (by simpa using eq)
  have eqv := congrArg (padicValRat 2) eq
  have p2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  rw [padicValRat.mul (rational_unit_ne u) nq,
      padicValRat.mul (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (rational_unit_ne v)) (pow_ne_zero _ tn),
      padicValRat.mul (by norm_num : (2 : ℚ) ≠ 0) (rational_unit_ne v),
      padicValRat.pow, rational_unit_value, rational_unit_value, p2] at eqv
  exact ⟨padicValRat 2 t, by omega⟩

theorem represents_iff {q : ℚ} (nq : q ≠ 0) : Represents q ↔ Odd (padicValRat 2 q) :=
  ⟨odd_value_of_represents nq, of_odd_value nq⟩

end Erdos132.RationalOddSquareClass

#print axioms Erdos132.RationalOddSquareClass.of_odd_value
#print axioms Erdos132.RationalOddSquareClass.odd_value_of_represents
#print axioms Erdos132.RationalOddSquareClass.represents_iff
