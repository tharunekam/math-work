import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos77WeightBudget

open Finset

private theorem inverse_square (x : ℝ) (hx : 1≤x) :
    1/x^2 ≤ 1/(x-1/2)-1/(x+1/2) := by
  have lo : 0<x-1/2 := by linarith
  have hi : 0<x+1/2 := by linarith
  calc
    1/x^2 ≤ 1/((x-1/2)*(x+1/2)) :=
      one_div_le_one_div_of_le (mul_pos lo hi) (by nlinarith)
    _ = 1/(x-1/2)-1/(x+1/2) := by
      field_simp [ne_of_gt lo,ne_of_gt hi]
      <;> ring

private theorem inverse_square_segment (l : ℕ) (pos : 0<l) (k : ℕ) :
    (∑ i∈range k,1/((l:ℝ)+i)^2) ≤
      1/((l:ℝ)-1/2)-1/((l:ℝ)+k-1/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have one : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
    have nonneg : (0:ℝ)≤k := by positivity
    have term := inverse_square ((l:ℝ)+k) (by linarith)
    rw [sum_range_succ,Nat.cast_succ]
    calc
      _ ≤ (1/((l:ℝ)-1/2)-1/((l:ℝ)+k-1/2)) +
          (1/((l:ℝ)+k-1/2)-1/((l:ℝ)+k+1/2)) := add_le_add ih term
      _ = _ := by
        rw [show (l:ℝ)+(k+1)-1/2=l+k+1/2 by ring]
        ring

/-- An upper bound uniform in every finite set of allowed integer levels. -/
theorem inverse_square_tail (S : Finset ℕ) (l : ℕ) (pos : 0<l)
    (lower : ∀ j∈S,l≤j) : (∑ j∈S,1/(j:ℝ)^2)≤1/((l:ℝ)-1/2) := by
  let N := S.sup id + 1
  have sub : S⊆Ico l N := by
    intro j hj
    exact mem_Ico.mpr ⟨lower j hj,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)⟩
  have partial := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun j _ _ => show 0≤1/(j:ℝ)^2 by positivity)
  have estimate := inverse_square_segment l pos (N-l)
  have one : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have nn : (0:ℝ)≤((N-l:ℕ):ℝ) := by positivity
  have positive : 0<(l:ℝ)+(N-l:ℕ)-1/2 := by linarith
  have removed : 0≤1/((l:ℝ)+(N-l:ℕ)-1/2) := le_of_lt (one_div_pos.mpr positive)
  calc
    _ ≤ ∑ j∈Ico l N,1/(j:ℝ)^2 := partial
    _ = ∑ i∈range (N-l),1/((l:ℝ)+i)^2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.cast_add]
    _ ≤ _ := by linarith

theorem inverse_square_from_two (S : Finset ℕ) (lower : ∀ j∈S,2≤j) :
    (∑ j∈S,1/(j:ℝ)^2)≤2/3 := by
  have bound := inverse_square_tail S 2 (by decide) lower
  norm_num at bound ⊢
  exact bound

/-- The two elementary end estimates in the uniform +2 comparison. -/
theorem near_maximum_mass (e m : ℝ) (e0 : 0≤e) (e3 : e≤1/3)
    (rest : m≤(2/3+6/5)*e) : (1-e)^3 + m≤1 := by
  have main : e^2≤e/3 := by nlinarith [mul_nonneg e0 (sub_nonneg.mpr e3)]
  have cube : 0≤e^3 := pow_nonneg e0 _
  nlinarith only [main,cube,e0,rest]

theorem away_maximum_mass (x m : ℝ) (x0 : 0≤x) (xcap : x≤2/3)
    (rest : m≤2/3) : x^3+m≤1 := by
  have h : x^3≤(2/3:ℝ)^3 := pow_le_pow_left₀ x0 xcap 3
  nlinarith

/-- With integer profile exponent at least two, counting each small level
by e² avoids the triangular-number estimate altogether. -/
theorem near_maximum_four (e m : ℝ) (e0 : 0≤e) (e3 : e≤1/3)
    (rest : m≤(1+6/5)*e) : (1-e)^4+m≤1 := by
  have emul : 0≤e*(1/3-e) := mul_nonneg e0 (by linarith)
  have low : (2/3:ℝ)^3≤(1-e)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have bonus := mul_le_mul_of_nonneg_right low e0
  have cubic : 0≤e^3 := pow_nonneg e0 _
  nlinarith only [e0,emul,rest,cubic,bonus]

end Erdos77WeightBudget

#print axioms Erdos77WeightBudget.inverse_square_tail
#print axioms Erdos77WeightBudget.inverse_square_from_two
#print axioms Erdos77WeightBudget.near_maximum_mass
#print axioms Erdos77WeightBudget.away_maximum_mass
#print axioms Erdos77WeightBudget.near_maximum_four
