import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberGcdScaling
import FleetResearch.W23.A401119.FiberGcdPolynomial
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

end

section

open OMA.S_oeis_a401119
open Polynomial

noncomputable def fiberGcdDegree (n d : ℕ) (b : GaloisField 2 n) : ℕ :=
  (EuclideanDomain.gcd (X^(2^n)-X) ((X+1)^d+X^d-C b)).natDegree

end

end MathFleet.W23.A401119
