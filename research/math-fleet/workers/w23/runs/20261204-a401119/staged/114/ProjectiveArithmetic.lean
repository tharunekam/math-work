import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ProjectiveRoots
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

noncomputable def goldProjectivePolynomial (K : Type*) [CommRing K] (t : ℕ) : K[X] :=
  X^(2^t+1)+(X+1)

theorem add_one_binary_power_ring {R : Type*} [CommRing R] (h2 : (1:R)+1=0)
    (z : R) (k : ℕ) : (z+1)^(2^k)=z^(2^k)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul,pow_mul,ih]
    linear_combination z^(2^k)*h2

end

end MathFleet.W23.A401119
