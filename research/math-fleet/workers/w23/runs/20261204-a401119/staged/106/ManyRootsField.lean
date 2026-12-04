import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {R : Type*} [CommRing R]

def packedX (w red a : ℕ) : ℕ :=
  ((a*2) ^^^ (if (a*2).testBit w then red else 0)) % 2^w

def packedMulAux (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => (if b.testBit 0 then a else 0) ^^^ packedX w red (packedMulAux w red a k (b/2))

def packedMul (w red a b : ℕ) : ℕ := packedMulAux w red a w b % 2^w

def packedPow (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d =>
    let p := packedPow w red a k (d/2)
    let sq := packedMul w red p p
    if d % 2 = 1 then packedMul w red sq a else sq

end

section

open OMA.S_oeis_a401119
open Polynomial

def manyNeighbourCheck (t g w red : ℕ) : Bool :=
  decide (2 ≤ w ∧ g < 2^t) && ((packedPow w red 2 (t+1) (2^t)==2) &&
    ((packedPow w red 2 t g==1) && (packedPow w red 3 t g==1)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem many_neighbours_checked_factors :
    manyNeighbourCheck 24 3133 48 21097236928913=true ∧
    manyNeighbourCheck 30 49981 120 16047824465237034601762181202170241=true ∧
    manyNeighbourCheck 36 76627 72 101355623796656241985=true := by
  decide +kernel

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

open OMA.S_oeis_a401119

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

end

end MathFleet.W23.A401119
