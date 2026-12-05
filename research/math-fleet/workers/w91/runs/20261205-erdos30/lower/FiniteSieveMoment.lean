import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Uniform error propagation for finite inclusion-exclusion, also inside a tail class. -/

namespace W91.FiniteSieveMoment

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- The restriction W allows the same estimates to count core survivors
lying in one additional residue class. The empty intersection is the full universe. -/
theorem sifted_window_error (P : Finset ι) (bad : ι → Finset α) (W : Finset α)
    (w : ι → ℝ) (Q E : ℝ)
    (hc : ∀ T ∈ P.powerset, |(((T.inf bad) ∩ W).card : ℝ) -
      Q * ∏ i ∈ T, w i| ≤ E) :
    |(((P.inf fun i => (bad i)ᶜ) ∩ W).card : ℝ) -
      Q * ∏ i ∈ P, (1-w i)| ≤ (2:ℝ)^P.card * E := by
  classical
  have hcount (S : Finset α) :
      (∑ a ∈ S, (if a ∈ W then (1:ℝ) else 0)) = ((S ∩ W).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter]
  have hactual : (((P.inf fun i => (bad i)ᶜ) ∩ W).card : ℝ) =
      ∑ T ∈ P.powerset, (-1:ℝ)^T.card * (((T.inf bad) ∩ W).card : ℝ) := by
    simpa only [hcount,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using
      (Finset.inclusion_exclusion_sum_inf_compl P bad
        (fun a => if a ∈ W then (1:ℝ) else 0))
  have hmodel : Q * (∏ i ∈ P, (1-w i)) =
      ∑ T ∈ P.powerset, (-1:ℝ)^T.card * (Q * ∏ i ∈ T, w i) := by
    rw [Finset.prod_sub (fun _ : ι => (1:ℝ)) w P, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    simp only [Finset.prod_const_one,mul_one]
    ring
  let err (T : Finset ι) := (-1:ℝ)^T.card *
    ((((T.inf bad) ∩ W).card : ℝ) - Q * ∏ i ∈ T, w i)
  have herr (T : Finset ι) (hT : T ∈ P.powerset) : |err T| ≤ E := by
    simpa [err,abs_mul,abs_pow] using hc T hT
  have hid : (((P.inf fun i => (bad i)ᶜ) ∩ W).card : ℝ) -
      Q * (∏ i ∈ P, (1-w i)) = ∑ T ∈ P.powerset, err T := by
    rw [hactual,hmodel,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    dsimp only [err]
    ring
  rw [hid]
  calc
    |∑ T ∈ P.powerset, err T| ≤ ∑ T ∈ P.powerset, |err T| :=
      Finset.abs_sum_le_sum_abs err P.powerset
    _ ≤ ∑ _T ∈ P.powerset, E := Finset.sum_le_sum herr
    _ = (2:ℝ)^P.card * E := by simp [Finset.card_powerset,nsmul_eq_mul]

end W91.FiniteSieveMoment
