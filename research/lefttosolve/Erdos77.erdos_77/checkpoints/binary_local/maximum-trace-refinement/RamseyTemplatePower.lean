import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Erdos77PascalModel

open Finset

theorem two_value_power (x y p : ℕ) (yx : y≤x) :
    x^p+(2^p-1)*y^p≤(x+y)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have lower := Nat.mul_le_mul_right x ih
    have doubled : (2*y)^p≤(x+y)^p := Nat.pow_le_pow_left (by omega) _
    rw [Nat.mul_pow] at doubled
    have upper := Nat.mul_le_mul_right y doubled
    have swap := Nat.mul_le_mul_left ((2^p-1)*y^p) yx
    have nz : 0<(2:ℕ)^p := Nat.pow_pos (by omega) 
    have count : (2:ℕ)^(p+1)-1=(2^p-1)+2^p := by rw [pow_succ]; omega
    rw [count,pow_succ x p,pow_succ y p,pow_succ (x+y) p]
    nlinarith only [lower,upper,swap]

private theorem sum_powers_le {ι : Type*} (S : Finset ι) (f : ι → ℕ) (p z : ℕ)
    (cap : ∀ j∈S, f j≤z) : (∑ j∈S,f j^p)≤S.card*z^p := by
  simpa only [nsmul_eq_mul,Nat.cast_id] using
    S.sum_le_card_nsmul (fun j => f j^p) (z^p) (fun j hj => Nat.pow_le_pow_left (cap j hj) _)

/-- The area-power inequality for a template of at most 2^p vertices.
Every two different normalized block areas sum to at most one. -/
theorem pairwise_power_budget {ι : Type*} (S : Finset ι) (f : ι → ℕ) (p M : ℕ)
    (width : S.card≤2^p) (each : ∀ i∈S, f i≤M)
    (pair : ∀ i∈S, ∀ j∈S, i≠j → f i+f j≤M) :
    (∑ i∈S,f i^p)≤M^p := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi,largest⟩ := S.exists_max_image f hS
    by_cases half : 2*f i≤M
    · calc
        _ ≤ S.card*f i^p := sum_powers_le S f p _ largest
        _ ≤ 2^p*f i^p := Nat.mul_le_mul_right _ width
        _ = (2*f i)^p := (Nat.mul_pow ..).symm
        _ ≤ M^p := Nat.pow_le_pow_left half _
    · let y := M-f i
      have top := each i hi
      have remainder : (∑ j∈S.erase i,f j^p)≤(S.card-1)*y^p := by
        rw [← Finset.card_erase_of_mem hi]
        apply sum_powers_le
        intro j hj
        have members := Finset.mem_erase.mp hj
        have room := pair j members.2 i hi members.1
        dsimp [y]
        omega
      calc
        _ = f i^p + ∑ j∈S.erase i,f j^p := (Finset.add_sum_erase S _ hi).symm
        _ ≤ f i^p+(S.card-1)*y^p := Nat.add_le_add_left remainder _
        _ ≤ f i^p+(2^p-1)*y^p := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right width 1)) _
        _ ≤ (f i+y)^p := two_value_power _ _ _ (by dsimp [y]; omega)
        _ = _ := by rw [show f i+y=M by dsimp [y]; omega]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    exact Nat.zero_le _

/-- Pairwise red and blue alternatives imply the budget for the two
weighted clique capacities of any bounded-size substitution template. -/
theorem weighted_template_budget {ι : Type*} (S : Finset ι) (a b : ι → ℕ) (p A B : ℕ)
    (width : S.card≤2^p) (red : ∀ i∈S, a i≤A) (blue : ∀ i∈S, b i≤B)
    (edge : ∀ i∈S, ∀ j∈S, i≠j → a i+a j≤A ∨ b i+b j≤B) :
    (∑ i∈S,(a i*b i)^p)≤(A*B)^p := by
  apply pairwise_power_budget S _ p (A*B) width
  · exact fun i hi => Nat.mul_le_mul (red i hi) (blue i hi)
  · intro i hi j hj ne
    rcases edge i hi j hj ne with sumR|sumB
    · calc
        _ ≤ a i*B+a j*B := Nat.add_le_add (Nat.mul_le_mul_left _ (blue i hi))
          (Nat.mul_le_mul_left _ (blue j hj))
        _ = (a i+a j)*B := (Nat.add_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ sumR
    · calc
        _ ≤ A*b i+A*b j := Nat.add_le_add (Nat.mul_le_mul_right _ (red i hi))
          (Nat.mul_le_mul_right _ (red j hj))
        _ = A*(b i+b j) := (Nat.mul_add ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ sumB

end Erdos77PascalModel

#print axioms Erdos77PascalModel.pairwise_power_budget
#print axioms Erdos77PascalModel.weighted_template_budget
#print axioms Erdos77PascalModel.two_value_power
