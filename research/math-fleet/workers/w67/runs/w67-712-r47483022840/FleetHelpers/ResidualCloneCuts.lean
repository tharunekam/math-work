import Mathlib.Tactic

namespace FleetHelpers.ResidualCloneCuts

/-- In a perturbation of two distinct unit weights, `both` counts the ordinary
codegree plus one if the pair is directed, and `skew` is the reverse arc
indicator minus the forward indicator. -/
def pairScore (base li lj di dj both skew s : ℤ) : ℤ :=
  base + (li-lj)*s + (di+dj-2*both)*s^2 + skew*s^3

theorem endpoint_costs (bi bj qi qj ui uj delta skew : ℤ) :
    let li := 137 + bi + 2*qi + ui
    let lj := 137 + bj + 2*qj + uj
    let both := 8 + qi + qj - delta
    let p := pairScore 759 li lj (6+ui) (6+uj) both skew
    (759 - p 1 = 4 + 4*qj + bj - bi - 2*ui - skew - 2*delta) ∧
    (759 - p (-1) = 4 + 4*qi + bi - bj - 2*uj + skew - 2*delta) := by
  dsimp [pairScore]
  constructor <;> ring

theorem endpoint_cut (li lj di dj both skew : ℤ)
    (hp : pairScore 759 li lj di dj both skew 1 ≤ 759)
    (hm : pairScore 759 li lj di dj both skew (-1) ≤ 759) :
    |li-lj+skew| ≤ 2*both-di-dj := by
  simp only [pairScore] at hp hm
  norm_num at hp hm
  rw [abs_le]
  constructor <;> linarith

/-- Exact two-sided half-step cut conditional on the published upper bound.
The two premises compare the cubic at ±1/2 after clearing denominators. -/
theorem half_step_cut (slope quad skew : ℤ)
    (hp : (8*759 + 4*slope + 2*quad + skew) * 3 * 26880000000000000 ≤
      8 * 4096 * 14993367693127837)
    (hm : (8*759 - 4*slope + 2*quad - skew) * 3 * 26880000000000000 ≤
      8 * 4096 * 14993367693127837) :
    |4*slope+skew| + 2*quad ≤ 20 := by
  have h₁ : 4*slope + 2*quad + skew ≤ 20 := by omega
  have h₂ : -(4*slope + skew) + 2*quad ≤ 20 := by omega
  rw [← le_sub_iff_add_le, abs_le]
  omega

end FleetHelpers.ResidualCloneCuts
