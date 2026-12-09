import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Fintype
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- A monic split polynomial admits a finite list of all its roots,
with multiplicity and the exact product identity preserved. -/
theorem monic_split_root_list {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) (monic : P.Monic) (n : ℕ) (degree : P.natDegree = n)
    (split : P.Splits) :
    ∃ r : Fin n → R, P = Finset.univ.prod (fun j : Fin n => X - C (r j)) ∧ ∀ j, P.eval (r j) = 0 := by
  classical
  let e : Fin n ≃ P.roots := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Multiset.card_coe, ← split.natDegree_eq_card_roots, degree])
  let r : Fin n → R := fun j => (e j : R)
  have factor : P = Finset.univ.prod (fun j : Fin n => X - C (r j)) := by
    calc
      P = (P.roots.map (fun a => X - C a)).prod := split.eq_prod_roots_of_monic monic
      _ = Finset.univ.prod (fun j : P.roots => X - C (j : R)) := by
        rw [← Multiset.map_univ]
        rfl
      _ = Finset.univ.prod (fun j : Fin n => X - C (r j)) :=
        (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  refine ⟨r, factor, ?_⟩
  intro j
  rw [factor, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Separability on the special fibre guarantees distinct reductions
of every indexed integral root in a split monic polynomial. -/
theorem split_root_reductions_injective {R k ι : Type*} [CommRing R] [Field k] [Fintype ι]
    (q : R →+* k) (P : R[X]) (r : ι → R)
    (factor : P = Finset.univ.prod (fun j : ι => X - C (r j))) (separable : (P.map q).Separable) :
    Function.Injective (fun j => q (r j)) := by
  have mapped : P.map q = Finset.univ.prod (fun j : ι => X - C (q (r j))) := by
    rw [factor, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
  exact (mapped ▸ separable).injective_of_prod_X_sub_C

#print axioms monic_split_root_list
#print axioms split_root_reductions_injective
end
end BealCM.FiveFibre.GeometricOdd
