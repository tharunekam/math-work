import SevenGridLink
import SevenGridP0Complete
import SevenGridP1Complete
import PositiveSmallComplete
import Mathlib.Algebra.Order.Archimedean.Basic

open scoped goldenRatio
namespace A154258.MaximumCommonPrime.Positive
open A154258.SevenGrid A154258.ShiftDifference

private theorem all_phases (ph : Fin 2) (y z u v w : ℕ) :
    GridPoint ph.val y → GridPoint ph.val z → GridPoint ph.val u → GridPoint ph.val v →
    GridPoint ph.val w → y+299992≤z → z≤y+486008 → Within y z 1 u → Within y z 2 v →
    Within y z 3 w → False := by
  fin_cases ph
  · exact P0.phase_excluded
  · exact P1.phase_excluded

private theorem phi_35 : φ^35<(30000000:ℝ) := by
  have h : value 74=φ^(35:ℕ) := by
    have h := value_signed (i:=74) (by decide) (by decide)
    rw [show ((74:ℕ):ℤ)-39=((35:ℕ):ℤ) by decide, zpow_natCast] at h
    exact h
  have c : coeff 74=(5702887,9227465) := by decide +kernel
  rw [←h,value,c]
  push_cast
  linarith only [Real.goldenRatio_lt_two]

/-- Among all positive-index Fibonacci-plus-square shifts, no seven terms form an arithmetic progression. -/
theorem no_seven {x d : ℕ} (positive : 0<d) (rows : ∀ h : Fin 7, PositiveOff (x+h.val*d)) : False := by
  by_cases small : d≤30000000
  · exact no_seven_through_thirty_million positive small rows
  have dx : (30000000:ℝ)<(d:ℝ) := by exact_mod_cast (show 30000000<d by omega)
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show (1:ℝ)≤(d:ℝ) by linarith) Real.one_lt_goldenRatio
  have n35 : 35≤n := by
    by_contra! lower
    have mono := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show n+1≤35 by omega)
    linarith only [mono,phi_35,hi,dx]
  choose s t bounds eq using (show ∀ i : Fin 7, ∃ a b, (2≤a ∧ 2≤b) ∧ shift a b=x+i.val*d from rows)
  refine large_seven_from_two_phases s t n (x:ℝ) (d:ℝ) n35 lo hi ?_ all_phases
  intro h
  have e : Nat.fib (s h)+(Nat.fib (t h))^2=x+h.val*d := eq h
  exact_mod_cast e

theorem six_consecutive (h : Fin 6) : PositiveOff (2+h.val) := by
  fin_cases h
  · exact ⟨2,2,by decide,by decide⟩
  · exact ⟨3,2,by decide,by decide⟩
  · exact ⟨4,2,by decide,by decide⟩
  · exact ⟨2,3,by decide,by decide⟩
  · exact ⟨5,2,by decide,by decide⟩
  · exact ⟨4,3,by decide,by decide⟩

#print axioms no_seven
#print axioms six_consecutive
end A154258.MaximumCommonPrime.Positive
