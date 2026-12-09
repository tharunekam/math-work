import FiveRegisteredGoodCharts
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.QuadraticAlgebra.Basic

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The two relative affine charts really are finite free double covers,
with basis 1 and the ordinate over the polynomial base. -/
abbrev doubleCover {R : Type*} [CommRing R] (P : R[X]) := QuadraticAlgebra R[X] P 0

def doubleCoverBasis {R : Type*} [CommRing R] (P : R[X]) :
    Module.Basis (Fin 2) R[X] (doubleCover P) := QuadraticAlgebra.basis P 0

theorem square_mem_of_square_in_valuation_ring {K : Type*} [Field K] (O : ValuationSubring K) (v : K)
    (hv : v^2∈O) : v∈O := by
  rcases O.mem_or_inv_mem v with h|h
  · exact h
  · have m := O.mul_mem hv h
    by_cases z : v=0
    · simpa [z] using O.zero_mem
    · have e : v^2*v⁻¹=v := by field_simp
      simpa only [e] using m

theorem polynomial_integral_at {K : Type*} [Field K] (O : ValuationSubring K)
    (P : O[X]) (x : K) (hx : x∈O) :
    (P.map O.toSubring.subtype).eval x∈O := by
  let u : O := ⟨x,hx⟩
  have H : (P.map O.toSubring.subtype).eval x=O.toSubring.subtype (P.eval u) := by
    rw [eval_map]
    exact eval₂_at_apply _ _
  rw [H]
  exact (P.eval u).property

private theorem affine_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (A λ : R) (E : Fin 5→R) :
    (affineBranch A λ E).map f=affineBranch (f A) (f λ) (fun j=>f (E j)) := by
  simp [affineBranch]
private theorem infinity_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (A λ : R) (E : Fin 5→R) :
    (infinityBranch A λ E).map f=infinityBranch (f A) (f λ) (fun j=>f (E j)) := by
  simp [infinityBranch]

/-- Every finite generic point of the two-chart cover extends to an
integral point of one chart over every valuation subring of its field.
For a nonintegral abscissa the extension is forced onto the reciprocal
chart. This is the existence calculation for the valuative criterion. -/
theorem valuative_extension {K : Type*} [Field K] (O : ValuationSubring K)
    (A λ : O) (E : Fin 5→O) (x v : K)
    (he : v^2=(affineBranch (A:K) (λ:K) (fun j=>(E j:K))).eval x) :
    (x∈O ∧ v∈O) ∨ (x≠0 ∧ x⁻¹∈O ∧ v*(x⁻¹)^3∈O ∧
      (v*(x⁻¹)^3)^2=(infinityBranch (A:K) (λ:K) (fun j=>(E j:K))).eval x⁻¹) := by
  by_cases hx : x∈O
  · left
    refine ⟨hx,square_mem_of_square_in_valuation_ring O v ?_⟩
    rw [he,←affine_map O.toSubring.subtype A λ E]
    exact polynomial_integral_at O _ x hx
  · right
    have n : x≠0 := by intro h; exact hx (h ▸ O.zero_mem)
    have hinv := (O.mem_or_inv_mem x).resolve_left hx
    have tr := binary_chart_overlap (A:K) (λ:K) (fun j=>(E j:K)) x x⁻¹ (inv_mul_cancel₀ n)
    have hsq : (v*(x⁻¹)^3)^2=(infinityBranch (A:K) (λ:K) (fun j=>(E j:K))).eval x⁻¹ := by
      rw [tr,←he]; ring
    refine ⟨n,hinv,square_mem_of_square_in_valuation_ring O _ ?_,hsq⟩
    rw [hsq,←infinity_map O.toSubring.subtype A λ E]
    exact polynomial_integral_at O _ _ hinv

/-- The points already lying over infinity have integral ordinate. -/
theorem valuative_infinity {K : Type*} [Field K] (O : ValuationSubring K)
    (A λ : O) (E : Fin 5→O) (s : K)
    (hs : s^2=(infinityBranch (A:K) (λ:K) (fun j=>(E j:K))).eval 0) : s∈O := by
  apply square_mem_of_square_in_valuation_ring O
  rw [hs,←infinity_map O.toSubring.subtype A λ E]
  exact polynomial_integral_at O _ _ O.zero_mem

/-- Two integral extensions in different charts overlap at a unit
abscissa, and the comparison is exactly the inverse coordinate change. -/
theorem valuative_uniqueness {K : Type*} [Field K] (O : ValuationSubring K)
    (x v t s : O) (hxt : (x:K)*(t:K)=1) (hsv : (s:K)=(v:K)*(t:K)^3) :
    IsUnit x ∧ IsUnit t ∧ x*t=1 ∧ s=v*t^3 ∧ v=s*x^3 := by
  have et : x*t=1 := Subtype.ext hxt
  have es : s=v*t^3 := Subtype.ext hsv
  have inv : v=s*x^3 := by rw [es]; calc v=v*(x*t)^3 := by rw [et]; ring
                                      _=v*t^3*x^3 := by ring
  exact ⟨isUnit_iff_exists_inv.mpr ⟨t,et⟩,isUnit_iff_exists_inv.mpr ⟨x,mul_comm x t ▸ et⟩,et,es,inv⟩

#print axioms doubleCoverBasis
#print axioms valuative_extension
#print axioms valuative_infinity
#print axioms valuative_uniqueness
end
end BealCM.FiveFibre.IntegralTower
