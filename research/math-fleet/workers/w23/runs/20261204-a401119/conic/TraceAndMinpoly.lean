import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CarlitzPolynomials
import Mathlib

namespace MathFleet.W23.A401119
open Polynomial IntermediateField Module

theorem carlitz_binary_monic {f : Polynomial (ZMod 2)} (hf : f ≠ 0) : f.Monic := by
  have hn : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  change f.leadingCoeff = 1
  generalize f.leadingCoeff = c at hn ⊢
  fin_cases c <;> simp_all

theorem carlitz_reciprocal_minpoly_dvd {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {x : L} (hx : x ≠ 0) : minpoly (ZMod 2) x⁻¹ ∣ (minpoly (ZMod 2) x).reverse := by
  let _ : Invertible x := invertibleOfNonzero hx
  apply minpoly.dvd
  change eval₂ (algebraMap (ZMod 2) L) x⁻¹ (minpoly (ZMod 2) x).reverse = 0
  have h := (eval₂_reverse_eq_zero_iff (algebraMap (ZMod 2) L) x (minpoly (ZMod 2) x)).mpr
    (minpoly.aeval (ZMod 2) x)
  simpa only [invOf_eq_inv] using h

theorem carlitz_inverse_minpoly_degree {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    (minpoly (ZMod 2) x⁻¹).natDegree = (minpoly (ZMod 2) x).natDegree := by
  have h {y : L} (hy : y ≠ 0) : (minpoly (ZMod 2) y⁻¹).natDegree ≤ (minpoly (ZMod 2) y).natDegree :=
    (natDegree_le_of_dvd (carlitz_reciprocal_minpoly_dvd hy)
      (fun h => minpoly.ne_zero (IsIntegral.of_finite (ZMod 2) y) (reverse_eq_zero.mp h))).trans
      (reverse_natDegree_le _)
  exact le_antisymm (h hx) (by simpa only [inv_inv] using h (inv_ne_zero hx))

theorem carlitz_inverse_minpoly {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    (minpoly (ZMod 2) x).reverse = minpoly (ZMod 2) x⁻¹ := by
  have hr : (minpoly (ZMod 2) x).reverse ≠ 0 :=
    fun h => minpoly.ne_zero (IsIntegral.of_finite (ZMod 2) x) (reverse_eq_zero.mp h)
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite (ZMod 2) x⁻¹))
    (carlitz_binary_monic hr) (carlitz_reciprocal_minpoly_dvd hx)
  rw [carlitz_inverse_minpoly_degree hx]
  exact reverse_natDegree_le _

theorem carlitz_inverse_nextCoeff {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    (minpoly (ZMod 2) x⁻¹).nextCoeff = (minpoly (ZMod 2) x).coeff 1 := by
  have h := coeff_one_reverse (minpoly (ZMod 2) x⁻¹)
  rw [carlitz_inverse_minpoly (inv_ne_zero hx),inv_inv] at h
  exact h.symm

theorem carlitz_rank_quotient {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] (x : L) :
    finrank (ZMod 2)⟮x⟯ L = finrank (ZMod 2) L / (minpoly (ZMod 2) x).natDegree := by
  have h := Module.finrank_mul_finrank (ZMod 2) (ZMod 2)⟮x⟯ L
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 2) x)] at h
  rw [←h,Nat.mul_div_cancel_left _ (minpoly.natDegree_pos (IsIntegral.of_finite (ZMod 2) x))]

theorem carlitz_bit_smul (j : ℕ) (b : ZMod 2) : carlitzBit (j • b) = carlitzBit b ^ j := by
  induction j with
  | zero => simp [carlitzBit]
  | succ j ih => rw [succ_nsmul,pow_succ,carlitz_bit_add,ih]

theorem carlitz_trace_minpoly_weight {L : Type*} [Field L] [Algebra (ZMod 2) L]
    [FiniteDimensional (ZMod 2) L] {x : L} (hx : x ≠ 0) :
    carlitzBit (Algebra.trace (ZMod 2) L (x+x⁻¹)) =
      carlitzWeight (minpoly (ZMod 2) x) ^ (finrank (ZMod 2) L / (minpoly (ZMod 2) x).natDegree) := by
  have hneg (v : ZMod 2) : -v=v := by fin_cases v <;> decide
  rw [map_add,trace_eq_finrank_mul_minpoly_nextCoeff (ZMod 2) x,
    trace_eq_finrank_mul_minpoly_nextCoeff (ZMod 2) x⁻¹,carlitz_rank_quotient x,
    carlitz_rank_quotient x⁻¹,carlitz_inverse_minpoly_degree hx,carlitz_inverse_nextCoeff hx,
    hneg,hneg,←mul_add,←nsmul_eq_mul,carlitz_bit_smul]
  rfl

end MathFleet.W23.A401119
