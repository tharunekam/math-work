import FleetResearch.W104.A401119.SplitEliminant
import FleetResearch.W23.A401119.PairFiber

set_option autoImplicit false

namespace A401119.DifferentialResultant

open Polynomial Classical OMA.S_oeis_a401119
open MathFleet.W23.A401119 A401119.SplitEliminant
open scoped Polynomial BigOperators
noncomputable section

def pairPolynomial (K : Type*) [Semiring K] : ℕ → K[X]
  | 0 => 0
  | 1 => 1
  | d+2 => pairPolynomial K (d+1) + X * pairPolynomial K d

theorem eval_pairPolynomial {K : Type*} [Field K] [CharP K 2] (y : K) (d : ℕ) :
    (pairPolynomial K d).eval y = dicksonPairValue y d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [pairPolynomial, dicksonPairValue]
  | one => simp [pairPolynomial, dicksonPairValue]
  | more d h₀ h₁ =>
    simp [pairPolynomial, dicksonPairValue, h₀, h₁]

abbrev K (n : ℕ) := GaloisField 2 n

def traceCentres (n : ℕ) [Fintype (K n)] : Finset (K n) :=
  Finset.univ.filter (fun y => Algebra.trace (ZMod 2) (K n) y=0)

/-- Both variables are polynomials. The outer one is the parameter variable,
and the coefficient ring contains the output variable. -/
def eliminant (n d : ℕ) [Fintype (K n)] : (K n)[X] :=
  let P : ((K n)[X])[X] := ∏ a ∈ traceCentres n, (X - C (C a))
  let g : ((K n)[X])[X] := C X - (pairPolynomial (K n) d).map C
  P.resultant g P.natDegree g.natDegree

/-- A single polynomial divisibility is equivalent to the differential
upper bound in the actual canonical statement. The normalized positive
four-attainment remains a separate condition of the parent reduction. -/
theorem diffUnif_le_four_iff_resultant (n d : ℕ) (hn : n ≠ 0) [Fintype (K n)] :
    diffUnif n d ≤ 4 ↔
      eliminant n d ∣ (X ^ Fintype.card (K n) - X : (K n)[X]) ^ 2 := by
  classical
  have hc (b : K n) :
      ((traceCentres n).filter (fun a => b=(pairPolynomial (K n) d).eval a)).card =
      Set.ncard {u : K n | Algebra.trace (ZMod 2) (K n) u=0 ∧ dicksonPairValue u d=b} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [traceCentres, eval_pairPolynomial, eq_comm]
  have hres : eliminant n d ∣ (X ^ Fintype.card (K n) - X : (K n)[X]) ^ 2 ↔
      ∀ b : K n, ((traceCentres n).filter
        (fun a => b=(pairPolynomial (K n) d).eval a)).card ≤ 2 :=
    resultant_projection_dvd_iff (traceCentres n) (pairPolynomial (K n) d) 2
  rw [hres, diffUnif_le_four_iff_trace_polynomial_two hn]
  simp only [hc]

end
end A401119.DifferentialResultant
