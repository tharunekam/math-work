import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

end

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

end

end MathFleet.W23.A401119
