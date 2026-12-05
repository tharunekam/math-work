module
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
public section

namespace Erdos132.PolynomialZeroCover

open Finset
open scoped Classical

universe u

/-- Nonzero polynomials covering all points of a finite affine space by
their zero sets must have total degree sum at least the field size. -/
theorem field_card_le_sum_degrees {F σ : Type u} {ι : Type*}
    [Field F] [Fintype F] [Finite σ] (I : Finset ι) (poly : ι → MvPolynomial σ F)
    (nonzero : ∀ i ∈ I, poly i≠0)
    (cover : ∀ v : σ → F, ∃ i ∈ I, MvPolynomial.eval v (poly i)=0) :
    Fintype.card F ≤ ∑ i ∈ I, (poly i).totalDegree := by
  classical
  let P := ∏ i ∈ I, poly i
  have nz : P≠0 := Finset.prod_ne_zero_iff.mpr nonzero
  have vanish (v : σ → F) : MvPolynomial.eval v P=0 := by
    obtain ⟨i,hi,he⟩ := cover v
    change MvPolynomial.eval v (∏ j ∈ I, poly j)=0
    rw [map_prod]
    exact Finset.prod_eq_zero hi he
  by_contra contra
  have strict : P.totalDegree < Fintype.card F :=
    lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd I poly) (Nat.lt_of_not_ge contra)
  have rdeg : P ∈ MvPolynomial.restrictDegree σ F (Fintype.card F-1) := by
    apply MvPolynomial.restrictTotalDegree_le_restrictDegree
    rw [MvPolynomial.mem_restrictTotalDegree]
    omega
  exact nz (MvPolynomial.eq_zero_of_eval_eq_zero (σ := σ) (K := F) P vanish rdeg)

end Erdos132.PolynomialZeroCover

#print axioms Erdos132.PolynomialZeroCover.field_card_le_sum_degrees
