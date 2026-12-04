module

public import Sextuple
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite ternary coefficient vectors and hyperplane normals used by the
six-element exclusion certificate. -/
@[expose] public section
namespace JSP801
open Finset

/-- The values 0,1,2 encode the three coefficients -1,0,1. -/
def trit (t : Fin 3) : ℤ := (t.val : ℤ)-1

theorem trit_range (t : Fin 3) : trit t = -1 ∨ trit t = 0 ∨ trit t = 1 := by
  have := t.isLt
  unfold trit
  omega

theorem signedIndependent_iff_trits {ι : Type*} [Fintype ι] (f : ι → ℤ) :
    SignedIndependent f ↔ ∀ t : ι → Fin 3, (∑ i, trit (t i)*f i) = 0 → ∀ i, t i = 1 := by
  constructor
  · intro ind t hz i
    have := ind (fun j ↦ trit (t j)) (fun j ↦ trit_range _) hz i
    apply Fin.ext
    change (t i).val = 1
    unfold trit at this
    omega
  · intro ok c coeff eq i
    let t (j : ι) : Fin 3 := if c j = -1 then 0 else if c j = 0 then 1 else 2
    have recovers (j) : trit (t j) = c j := by
      rcases coeff j with h | h | h <;> simp [t,trit,h]
    have h := ok t (by simpa only [recovers] using eq) i
    rw [← recovers i,h]
    decide

/-- Matrix multiplication associates over finite sums with integer coordinates. -/
theorem eval_combined_normal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℤ) (V : ι → κ → ℤ) (b : κ → ℤ) :
    (∑ i, c i * ∑ k, V i k * b k) = ∑ k, (∑ i, c i * V i k) * b k := by
  simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- Ruling out the 728 nontrivial finite coefficient codes gives an actual
dissociated six-element set of absolute integer values. -/
theorem six_of_normal_exclusion {κ : Type*} [Fintype κ]
    (V : Fin 6 → κ → ℤ) (b : κ → ℤ)
    (exclude : ∀ t : Fin 6 → Fin 3, (∃ i, t i ≠ 1) →
      (∑ k, (∑ i, trit (t i) * V i k) * b k) ≠ 0) :
    let A := univ.image (fun i ↦ |∑ k, V i k * b k|)
    AddDissociated (A : Set ℤ) ∧ A.card = 6 := by
  let f (i : Fin 6) : ℤ := ∑ k, V i k * b k
  have ind : SignedIndependent f := by
    apply (signedIndependent_iff_trits f).mpr
    intro t hz i
    by_contra neq
    apply exclude t ⟨i,neq⟩
    exact (eval_combined_normal (fun j ↦ trit (t j)) V b).symm.trans hz
  simpa only [f,Fintype.card_fin] using ind.dissociated_absolute_image

#print axioms signedIndependent_iff_trits
#print axioms eval_combined_normal
#print axioms six_of_normal_exclusion
end JSP801
