import IntervalDefect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral lifts of the two directions from the length-five 4/3 calculation. -/

namespace JSP550FourThirdsIntegral

open JSP550Defect

private def centered (x : ℤ) : ℤ := x * (x^2 - 1) * (x^2 - 4)

private theorem centered_block (n : ℕ) :
    centered ((n : ℤ) + 3) = (blockProduct n 5 : ℤ) := by
  simp [centered, blockProduct]
  ring

theorem eighteen_seventeen_unique (n m : ℕ)
    (hprod : 3 * blockProduct m 5 = 4 * blockProduct n 5)
    (hdir : 17 * (m+3) = 18 * (n+3)) : n = 14 ∧ m = 15 := by
  let g : ℤ := (m : ℤ) - n
  have hdir' : 17 * ((m : ℤ)+3) = 18 * ((n : ℤ)+3) := by exact_mod_cast hdir
  have hx : (n : ℤ)+3 = 17*g := by dsimp [g]; omega
  have hy : (m : ℤ)+3 = 18*g := by dsimp [g]; omega
  have hg : 0 < g := by omega
  have hp : 3 * (blockProduct m 5 : ℤ) = 4 * (blockProduct n 5 : ℤ) := by
    exact_mod_cast hprod
  rw [← centered_block m, ← centered_block n, hx, hy] at hp
  have hf : (-28:ℤ)*g*(g-1)*(g+1)*(383*g^2-2) = 0 := by
    calc
      _ = 3*centered (18*g) - 4*centered (17*g) := by unfold centered; ring
      _ = 0 := sub_eq_zero.mpr hp
  simp only [mul_eq_zero] at hf
  have hg1 : g = 1 := by omega
  omega

theorem six_impossible (n m : ℕ)
    (hprod : 3 * blockProduct m 5 = 4 * blockProduct n 5)
    (hdir : m+3 = 6 * (n+3)) : False := by
  have hy : (m : ℤ)+3 = 6*((n : ℤ)+3) := by exact_mod_cast hdir
  have hp : 3 * (blockProduct m 5 : ℤ) = 4 * (blockProduct n 5 : ℤ) := by
    exact_mod_cast hprod
  rw [← centered_block m, ← centered_block n, hy] at hp
  have hpos : 0 < 3*centered (6*((n : ℤ)+3)) - 4*centered ((n : ℤ)+3) := by
    unfold centered
    ring_nf
    positivity
  omega

theorem four_thirds_direction_overlap (n m : ℕ)
    (hprod : 3 * blockProduct m 5 = 4 * blockProduct n 5)
    (hdir : 17*(m+3) = 18*(n+3) ∨ m+3 = 6*(n+3)) : m < n+5 := by
  rcases hdir with h | h
  · obtain ⟨rfl, rfl⟩ := eighteen_seventeen_unique n m hprod h
    decide
  · exact (six_impossible n m hprod h).elim

#print axioms eighteen_seventeen_unique
#print axioms six_impossible
#print axioms four_thirds_direction_overlap

end JSP550FourThirdsIntegral
