import FiveBoundedSections
import Mathlib.RingTheory.AdicCompletion.Basic

open Polynomial Submodule
open scoped BigOperators
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

private theorem scalar_mod {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x≡y [SMOD (I^n • ⊤ : Submodule R R)] ↔ x-y∈I^n := by
  simp only [←Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem]

/-- A formal family of polynomials of uniformly bounded degree, over all
infinitesimal thickenings of an adically complete ring, algebraizes to a
unique ordinary polynomial. No general existence theorem for formal
coherent sheaves is used. -/
theorem bounded_algebraization {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (m : ℕ) (p : ℕ→R[X]) (coherent : ∀n j,(p n).coeff j-(p (n+1)).coeff j∈I^n)
    (bound : ∀n j,m<j → (p n).coeff j∈I^n) :
    ∃! P:R[X], (∀j,m<j → P.coeff j=0) ∧ ∀n j,(p n).coeff j-P.coeff j∈I^n := by
  classical
  have lift (j:ℕ) : ∃c:R,∀n,(p n).coeff j-c∈I^n := by
    let S := fun n=>(p n).coeff j
    have hs : AdicCompletion.IsAdicCauchy I R S :=
      (AdicCompletion.isAdicCauchy_iff I R S).2 fun n=>(scalar_mod I n _ _).2 (coherent n j)
    obtain ⟨c,hc⟩ := IsPrecomplete.prec' (I:=I) (M:=R) S hs
    exact ⟨c,fun n=>(scalar_mod I n _ _).1 (hc n)⟩
  choose c hc using lift
  let P := ∑j∈Finset.range (m+1),Polynomial.monomial j (c j)
  have cf (j:ℕ) : P.coeff j=if j≤m then c j else 0 := by
    simp only [P,finset_sum_coeff]
    by_cases hj : j≤m
    · rw [if_pos hj,Finset.sum_eq_single j]
      · simp
      · intro b _ h
        simp [coeff_monomial,h,Ne.symm h]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro b hb
      have h : b≠j := by have := Finset.mem_range.mp hb; omega
      simp [coeff_monomial,h,Ne.symm h]
  have pc (n j:ℕ) : (p n).coeff j-P.coeff j∈I^n := by
    rw [cf]
    split_ifs with h
    · exact hc j n
    · simpa using bound n j (by omega)
  refine ⟨P,⟨fun j h=>by rw [cf,if_neg (by omega)],pc⟩,?_⟩
  intro Q hQ
  ext j
  apply (IsHausdorff.eq_iff_smodEq (I:=I)).2
  intro n
  apply (scalar_mod I n _ _).2
  have h₁ := pc n j
  have h₂ := hQ.2 n j
  convert (I^n).sub_mem h₁ h₂ using 1 <;> ring

/-- Applied to the two free coordinates of a hyperelliptic O(m)-section,
the bound obtained from the reciprocal chart gives two algebraic
polynomials with the original residues at every level. -/
theorem algebraize_double_coordinates {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (m : ℕ) (A B : ℕ→R[X])
    (ca : ∀n j,(A n).coeff j-(A (n+1)).coeff j∈I^n)
    (cb : ∀n j,(B n).coeff j-(B (n+1)).coeff j∈I^n)
    (h : ∀n,∃C D:(R⧸I^n)[X],
      ((A n).map (Ideal.Quotient.mk (I^n))).toLaurent=
        LaurentPolynomial.invert C.toLaurent*LaurentPolynomial.T m ∧
      ((B n).map (Ideal.Quotient.mk (I^n))).toLaurent=
        LaurentPolynomial.invert D.toLaurent*LaurentPolynomial.T ((m:ℤ)-3)) :
    ∃P Q:R[X], (∀n j,(A n).coeff j-P.coeff j∈I^n) ∧
      ∀n j,(B n).coeff j-Q.coeff j∈I^n := by
  have jobs (n:ℕ) :
      (∀j,m<j → (A n).coeff j∈I^n) ∧ (∀j,m<j → (B n).coeff j∈I^n) := by
    obtain ⟨C,D,ht,hs⟩ := h n
    obtain ⟨ha,hb⟩ := double_cover_section_bounds m _ _ C D ht hs
    constructor
    · intro j hj
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [coeff_map] using ha j hj
    · intro j hj
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [coeff_map] using hb j (by omega)
  obtain ⟨P,⟨_,hp⟩,_⟩ := bounded_algebraization I m A ca (fun n=>(jobs n).1)
  obtain ⟨Q,⟨_,hq⟩,_⟩ := bounded_algebraization I m B cb (fun n=>(jobs n).2)
  exact ⟨P,Q,hp,hq⟩

#print axioms bounded_algebraization
#print axioms algebraize_double_coordinates
end
end BealCM.FiveFibre.FormalPicard
