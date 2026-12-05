module

public import ResidueFieldDiameters
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Algebra.MvPolynomial.Degrees

public section
namespace Erdos132.PolynomialResidueCount

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- If each rare squared distance remains a nonzero polynomial of degree at
most k under reduction, the field size is at most k times the rare count.
All parameter evaluations participate, independently of the number of variables. -/
theorem field_card_le_degree_mul_rare {K F σ : Type*}
    [CommRing K] [Field F] [Fintype F] [Finite σ]
    (A : Finset Plane) (coord : Plane → K × K) (emb : K →+* ℝ)
    (inj : Function.Injective emb)
    (coordinates : ∀ x ∈ A, emb (coord x).1 = x 0 ∧ emb (coord x).2 = x 1)
    (anisotropic : ∀ u v : F, u^2+v^2=0 → u=0 ∧ v=0)
    (size : (Fintype.card F)^2 < A.card)
    (red : K →+* MvPolynomial σ F) (lift : ℝ → K)
    (squares : ∀ d ∈ rareDistances A, emb (lift d) = d^2)
    (nonzero : ∀ d ∈ rareDistances A, red (lift d) ≠ 0)
    (k : ℕ) (degree : ∀ d ∈ rareDistances A, (red (lift d)).totalDegree ≤ k) :
    Fintype.card F ≤ k * (rareDistances A).card := by
  classical
  let P := ∏ d ∈ rareDistances A, red (lift d)
  have nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have vanishes (v : σ → F) : MvPolynomial.eval v P = 0 := by
    let ev := MvPolynomial.eval v
    obtain ⟨d,hd,a,b,hab,ha,hb⟩ := ResidueFieldDiameters.rare_in_residue_kernel
      A coord emb (ev.comp red) inj coordinates anisotropic size
    have hs : lift d = a^2+b^2 := inj ((squares d hd).trans hab.symm)
    have root : ev (red (lift d)) = 0 := by
      change (ev.comp red) (lift d) = 0
      simp only [hs,map_add,map_pow,ha,hb,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    change ev (∏ d ∈ rareDistances A, red (lift d)) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero hd root
  have deg : P.totalDegree ≤ k * (rareDistances A).card := calc
    P.totalDegree ≤ ∑ d ∈ rareDistances A, (red (lift d)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _d ∈ rareDistances A, k := sum_le_sum degree
    _ = k * (rareDistances A).card := by simp [Nat.mul_comm]
  by_contra contra
  have strict : P.totalDegree < Fintype.card F := lt_of_le_of_lt deg (Nat.lt_of_not_ge contra)
  have rdeg : P ∈ MvPolynomial.restrictDegree σ F (Fintype.card F-1) := by
    apply MvPolynomial.restrictTotalDegree_le_restrictDegree
    rw [MvPolynomial.mem_restrictTotalDegree]
    omega
  exact nz (MvPolynomial.eq_zero_of_eval_eq_zero (σ := σ) (K := F) P vanishes rdeg)

end Erdos132.PolynomialResidueCount

#print axioms Erdos132.PolynomialResidueCount.field_card_le_degree_mul_rare
