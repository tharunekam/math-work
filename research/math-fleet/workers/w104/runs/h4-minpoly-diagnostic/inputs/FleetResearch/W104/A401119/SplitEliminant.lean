import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option autoImplicit false

namespace A401119.SplitEliminant

open Polynomial Classical
open scoped Polynomial BigOperators
noncomputable section

universe u v
variable {A : Type u} {K : Type v} [Field K]

/-- Monic polynomial with the projected values as roots, preserving all
multiplicities even when different parameters have the same image. -/
def imagePolynomial (S : Finset A) (f : A → K) : K[X] :=
  ((S.val.map f).map (fun b : K => X - C b)).prod

theorem roots_imagePolynomial (S : Finset A) (f : A → K) :
    (imagePolynomial S f).roots = S.val.map f :=
  Polynomial.roots_multiset_prod_X_sub_C _

theorem imagePolynomial_eq_prod (S : Finset A) (f : A → K) :
    imagePolynomial S f = ∏ a ∈ S, (X - C (f a)) := by
  simp only [imagePolynomial, Finset.prod, Multiset.map_map, Function.comp_def]

/-- Divisibility by the B-th power of the finite-field vanishing polynomial
is equivalent, point for point, to the projection having fibres of size ≤ B.
Here both the projection and the set of allowed parameters are arbitrary. -/
theorem imagePolynomial_dvd_iff [Fintype K] (S : Finset A) (f : A → K) (B : ℕ) :
    imagePolynomial S f ∣ (X ^ Fintype.card K - X : K[X]) ^ B ↔
      ∀ b : K, (S.filter (fun a => b = f a)).card ≤ B := by
  classical
  have hn := FiniteField.X_pow_card_sub_X_ne_zero K
    (Fintype.one_lt_card : 1 < Fintype.card K)
  rw [imagePolynomial, Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero B hn),
    Polynomial.roots_pow, FiniteField.roots_X_pow_card_sub_X, Multiset.le_iff_count]
  have hc (b : K) :
      (B • (Finset.univ : Finset K).val).count b = B := by
    induction B with
    | zero => simp
    | succ k ih =>
      have hone : (Finset.univ : Finset K).val.count b = 1 :=
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ b)
      rw [succ_nsmul, Multiset.count_add, ih, hone]
  simp only [Multiset.count_map, hc, Finset.card, Finset.filter_val]

/-- A polynomial variable Z for output and a variable Y for the parameter.
After splitting the parameter polynomial the Sylvester resultant is exactly
the image polynomial, including when projected values coincide. -/
theorem resultant_linear_factors (S : Finset A) (u : A → K) (g : (K[X])[X]) :
    let P : (K[X])[X] := ∏ a ∈ S, (X - C (C (u a)))
    P.resultant g P.natDegree g.natDegree =
      ∏ a ∈ S, g.eval (C (u a)) := by
  classical
  dsimp only
  rw [Polynomial.resultant_prod_left _ _ _ _ (by simp) le_rfl]
  apply Finset.prod_congr rfl
  intro a _
  simpa using Polynomial.resultant_X_sub_C_pow_left (C (u a)) g 1 g.natDegree le_rfl

/-- The actual resultant criterion for a polynomial map on an arbitrary finite
parameter set in a finite field. Its specialization B=2 is the algebraic
bridge for the normalized binary monomial derivative on trace-zero centres. -/
theorem resultant_projection_dvd_iff [Fintype K] (S : Finset K) (F : K[X]) (B : ℕ) :
    let P : (K[X])[X] := ∏ a ∈ S, (X - C (C a))
    let g : (K[X])[X] := C X - F.map C
    P.resultant g P.natDegree g.natDegree ∣ (X ^ Fintype.card K - X : K[X]) ^ B ↔
      ∀ b : K, (S.filter (fun a => b = F.eval a)).card ≤ B := by
  classical
  dsimp only
  rw [resultant_linear_factors S (fun a => a)]
  simpa only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_map_apply,
    imagePolynomial_eq_prod] using (imagePolynomial_dvd_iff S F.eval B)

end
end A401119.SplitEliminant
