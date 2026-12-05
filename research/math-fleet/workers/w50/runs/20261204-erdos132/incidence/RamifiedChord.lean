import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

namespace Erdos132.RamifiedPinned

variable {p : ℕ} [Fact p.Prime]

def DeeperOdd (p : ℕ) (r b : ℚ) : Prop :=
  padicValRat p r < padicValRat p b ∧ Odd (padicValRat p b-padicValRat p r)

omit [Fact p.Prime] in
theorem prime_not_dvd_two (hp : 2 < p) : ¬ p ∣ 2 := by
  intro h
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)

theorem four_unit_value (hp : 2 < p) : padicValRat p (4 : ℚ)=0 := by
  have nd : ¬ p ∣ 4 := by
    change ¬p ∣ 2*2
    intro h
    exact ((Fact.out : p.Prime).dvd_mul.mp h).elim (prime_not_dvd_two hp) (prime_not_dvd_two hp)
  have nv := padicValNat.eq_zero_of_not_dvd nd
  simpa only [←padicValRat.of_nat, Nat.cast_ofNat, Nat.cast_zero] using congrArg (fun n : ℕ => (n : ℤ)) nv

theorem odd_of_nonzero_square_class {g d t : ℚ} (ng : g ≠ 0) (nd : d ≠ 0)
    (repr : d = g*t^2) (odd : Odd (padicValRat p g)) : Odd (padicValRat p d) := by
  have nt : t ≠ 0 := by
    rintro rfl
    simp [repr] at nd
  rw [repr,padicValRat.mul ng (pow_ne_zero _ nt),padicValRat.pow]
  obtain ⟨j,hj⟩ := odd
  exact ⟨j+padicValRat p t,by omega⟩

/-- An isosceles base either splits at strictly greater valuation with
opposite parity, or its normalized squared chord reduces to four. -/
theorem chord_dichotomy (hp : 2 < p) {r b : ℚ} (nr : r ≠ 0) (nb : b ≠ 0)
    (triangle : b=4*r ∨ Odd (padicValRat p (b*(4*r-b)))) :
    DeeperOdd p r b ∨ padicNorm p (4-b/r)<1 := by
  have ratio : 4-b/r=(4*r-b)/r := by field_simp [nr]
  by_cases nd : 4*r-b=0
  · right
    rw [ratio,nd,zero_div,padicNorm.zero]
    norm_num
  rcases triangle with eq | ⟨j,hj⟩
  · exact (nd (by rw [eq]; ring)).elim
  rw [padicValRat.mul nb nd] at hj
  have distinct : padicValRat p b ≠ padicValRat p (4*r-b) := by omega
  have sum : b+(4*r-b)=4*r := by ring
  have ns : b+(4*r-b) ≠ 0 := by rw [sum]; exact mul_ne_zero (by norm_num) nr
  have depth := padicValRat.add_eq_min ns nb nd distinct
  rw [sum,padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) nr,four_unit_value hp,zero_add] at depth
  by_cases deeper : padicValRat p r < padicValRat p b
  · left
    exact ⟨deeper,⟨j-padicValRat p r,by omega⟩⟩
  right
  have lt : padicValRat p r < padicValRat p (4*r-b) := by omega
  rw [ratio,padicNorm.eq_zpow_of_nonzero (div_ne_zero nd nr),padicValRat.div nd nr]
  apply zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  omega

end Erdos132.RamifiedPinned

#print axioms Erdos132.RamifiedPinned.four_unit_value
#print axioms Erdos132.RamifiedPinned.odd_of_nonzero_square_class
#print axioms Erdos132.RamifiedPinned.chord_dichotomy
