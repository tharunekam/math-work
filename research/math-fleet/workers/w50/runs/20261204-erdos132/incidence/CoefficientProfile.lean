import Mathlib

namespace Erdos132.CoefficientProfile

open Polynomial Finset

/-- Lift a polynomial over a fraction field after multiplication by one
nonzero scalar in the coefficient ring. The scalar is independent of X. -/
theorem lift_polynomial {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : K[X]) :
    ∃ d : R, ∃ P : R[X], algebraMap R K d ≠ 0 ∧
      P.map (algebraMap R K) = C (algebraMap R K d) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,A,ha,hA⟩ := hp
    obtain ⟨b,B,hb,hB⟩ := hq
    refine ⟨a*b,C b*A + C a*B, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero ha hb
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        hA,hB,map_mul]
      ring
  | monomial n x =>
    obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
    have hn : algebraMap R K (b : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    refine ⟨b,monomial n a,hn,?_⟩
    rw [Polynomial.map_monomial, C_mul_monomial, ← hab, mul_comm]

/-- A single scalar works for the entire finite family, including the defining
polynomial, coordinate numerators, coordinate denominator and ALL divisibility
witnesses. No specialization of a fraction field is asserted. -/
theorem lift_family {R K I : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Fintype I] (p : I → K[X]) :
    ∃ d : R, ∃ P : I → R[X], algebraMap R K d ≠ 0 ∧
      ∀ i, (P i).map (algebraMap R K) = C (algebraMap R K d) * p i := by
  classical
  choose a A ha hA using fun i => lift_polynomial (R := R) (p i)
  let d : R := ∏ i : I, a i
  have hd (i : I) : a i ∣ d := dvd_prod_of_mem a (mem_univ i)
  let b (i : I) : R := (hd i).choose
  have hb (i : I) : d = a i * b i := (hd i).choose_spec
  have hn : algebraMap R K d ≠ 0 := by
    simp only [d,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  refine ⟨d, fun i => C (b i) * A i, hn, ?_⟩
  intro i
  rw [Polynomial.map_mul, Polynomial.map_C, hA i, hb i]
  simp only [map_mul]
  ring

noncomputable def dsq {R V : Type*} [CommRing R] (N : V × Fin 2 → R[X])
    (e : V × V) : R[X] :=
  (N (e.1,0) - N (e.2,0))^2 + (N (e.1,1) - N (e.2,1))^2

/-- Degree-two homogeneity makes the common coefficient scalar cancel
EXACTLY: if D(N)-D(N')=f*q over the fraction field, the lifted
identity is D(lift N)-D(lift N')=(lift f)*(lift q), not merely a
guarded equality after evaluation. -/
theorem lift_square_relation {R K V : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (d : R) (N : V × Fin 2 → K[X]) (M : V × Fin 2 → R[X])
    (f q : K[X]) (F Q : R[X])
    (hN : ∀ i, (M i).map (algebraMap R K) = C (algebraMap R K d) * N i)
    (hf : F.map (algebraMap R K) = C (algebraMap R K d) * f)
    (hq : Q.map (algebraMap R K) = C (algebraMap R K d) * q)
    (e e' : V × V) (h : dsq N e - dsq N e' = f*q) :
    dsq M e - dsq M e' = F*Q := by
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [dsq,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_mul,hN,hf,hq]
  unfold dsq at h
  linear_combination (C (algebraMap R K d))^2 * h

/-- Specialization itself may be noninjective. The integral polynomial identity
alone ensures that no originally equal pair of labels splits at a root. -/
theorem equality_at_root {R K V : Type*} [CommRing R] [Field K]
    (eval : R[X] →+* K) (M : V × Fin 2 → R[X]) (F Q : R[X])
    (e e' : V × V) (h : dsq M e - dsq M e' = F*Q)
    (hr : eval F = 0) : eval (dsq M e) = eval (dsq M e') := by
  have he := congrArg eval h
  simp only [map_sub,map_mul,hr,zero_mul] at he
  exact sub_eq_zero.mp he

end Erdos132.CoefficientProfile

#print axioms Erdos132.CoefficientProfile.lift_polynomial
#print axioms Erdos132.CoefficientProfile.lift_family
#print axioms Erdos132.CoefficientProfile.lift_square_relation
#print axioms Erdos132.CoefficientProfile.equality_at_root
