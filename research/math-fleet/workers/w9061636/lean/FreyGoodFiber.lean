import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

namespace BealCM
open Polynomial

/-- The sextic defining the Pacetti–Villagra Torcomian genus-two pencil. -/
noncomputable def freySextic {K : Type*} [Field K] (t : K) : K[X] :=
  C 5 * X ^ 6 - C 12 * X ^ 5 + C (10 * t) * X ^ 3 + C (t ^ 2)

/-- Elimination of the two exceptional parameters works over every field of
characteristic prime to 30. -/
theorem no_double_root {K : Type*} [Field K] {t u : K}
    (h30 : (30 : K) ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hf : 5 * u ^ 6 - 12 * u ^ 5 + 10 * t * u ^ 3 + t ^ 2 = 0) :
    30 * u ^ 2 * (u ^ 3 - 2 * u ^ 2 + t) ≠ 0 := by
  intro hd
  have hu : u ≠ 0 := by
    rintro rfl
    simp [ht] at hf
  have h := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero h30 (pow_ne_zero _ hu))
  have h2 : (2 : K) ≠ 0 := by
    intro eq
    exact h30 (calc (30 : K) = 15 * 2 := by norm_num
                    _ = 0 := by rw [eq, mul_zero])
  have h4 : (4 : K) ≠ 0 := by
    simpa only [show (4 : K) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have ident :
      (5 * u ^ 6 - 12 * u ^ 5 + 10 * t * u ^ 3 + t ^ 2) +
      4 * u ^ 4 * (u ^ 2 - u - 1) =
      (u ^ 3 - 2 * u ^ 2 + t) *
      ((u ^ 3 - 2 * u ^ 2 + t) + 8 * u ^ 3 + 4 * u ^ 2) := by ring
  rw [hf, h, zero_add, zero_mul] at ident
  have hg := (mul_eq_zero.mp ident).resolve_left (mul_ne_zero h4 (pow_ne_zero _ hu))
  apply ht1
  apply sub_eq_zero.mp
  linear_combination h - (u - 1) * hg

/-- The sextic is separable over the original ground field; a common geometric
root would violate the elimination identity after scalar extension. -/
theorem frey_sextic_separable {K : Type*} [Field K] [CharZero K] {t : K}
    (ht : t ≠ 0) (ht1 : t ≠ 1) : (freySextic t).Separable := by
  let L := AlgebraicClosure K
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) L _ _).mpr
  intro u
  by_cases h : aeval u (freySextic t) = 0
  · right
    let s : L := algebraMap K L t
    have hs : s ≠ 0 := by
      exact (map_ne_zero (algebraMap K L)).mpr ht
    have hs1 : s ≠ 1 := by
      intro e
      apply ht1
      apply (algebraMap K L).injective
      simpa [s] using e
    have hf : 5 * u ^ 6 - 12 * u ^ 5 + 10 * s * u ^ 3 + s ^ 2 = 0 := by
      simpa [freySextic,s,mul_assoc,map_ofNat] using h
    have hn := no_double_root (K := L) (by norm_num) hs hs1 hf
    intro hz
    apply hn
    have deriv : (freySextic t).derivative=C 30*X^5-C 60*X^4+C (30*t)*X^2 := by
      unfold freySextic
      rw [derivative_add,derivative_add,derivative_sub,derivative_C_mul_X_pow,
        derivative_C_mul_X_pow,derivative_C_mul_X_pow,derivative_C,add_zero]
      norm_num only [Nat.reduceSub,Nat.cast_ofNat,map_mul,map_ofNat]
      ring
    change (aeval u) (freySextic t).derivative=0 at hz
    rw [deriv] at hz
    norm_num only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] at hz
    dsimp [s]
    linear_combination hz
  · exact Or.inl h

/-- The signed Fermat equation itself excludes both singular parameters. -/
theorem frey_separable_of_primitive_equation {K : Type*} [Field K] [CharZero K]
    {x y z : K} {p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (eqn : x ^ 5 + y ^ 3 = z ^ p) : (freySextic (-x ^ 5 / y ^ 3)).Separable := by
  apply frey_sextic_separable (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hx)) (pow_ne_zero _ hy))
  intro one
  have h := (div_eq_iff (pow_ne_zero _ hy)).mp one
  apply pow_ne_zero p hz
  rw [← eqn]
  linear_combination -h

#print axioms no_double_root
#print axioms frey_sextic_separable
#print axioms frey_separable_of_primitive_equation
end BealCM
