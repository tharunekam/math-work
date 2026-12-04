import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial OMA.S_oeis_a401119

noncomputable def binaryPairPolynomial : ℕ → (ZMod 2)[X]
  | 0 => 0
  | 1 => 1
  | d+2 => binaryPairPolynomial (d+1)+X*binaryPairPolynomial d

noncomputable def binaryTracePolynomial (n:ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n,X^(2^i)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

def dicksonPairValue (t : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | d+2 => dicksonPairValue t (d+1)+t*dicksonPairValue t d

end

section

open Polynomial OMA.S_oeis_a401119

theorem binary_pair_polynomial_eval {K:Type*} [Field K] [CharP K 2]
    (f:ZMod 2 →+* K) (u:K) (d:ℕ) :
    (binaryPairPolynomial d).eval₂ f u = dicksonPairValue u d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [binaryPairPolynomial,dicksonPairValue]
  | one => simp [binaryPairPolynomial,dicksonPairValue]
  | more d h0 h1 => simp [binaryPairPolynomial,dicksonPairValue,eval₂_add,eval₂_mul,h0,h1]

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

end

section

open Polynomial OMA.S_oeis_a401119

theorem binary_trace_polynomial_eval {K:Type*} [Field K] [CharP K 2]
    (f:ZMod 2 →+* K) (u:K) (n:ℕ) : (binaryTracePolynomial n).eval₂ f u=asTraceSum n u := by
  induction n with
  | zero => simp [binaryTracePolynomial,asTraceSum]
  | succ n ih =>
    have h : binaryTracePolynomial (n+1)=binaryTracePolynomial n+X^(2^n) :=
      Finset.sum_range_succ _ _
    rw [h,eval₂_add,ih,asTraceSum_succ,eval₂_pow,eval₂_X]

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

end

end MathFleet.W23.A401119
