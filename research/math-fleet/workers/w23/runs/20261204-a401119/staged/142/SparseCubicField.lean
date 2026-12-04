import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def cubicThirtySixSeeds : Finset ℕ :=
  ([521,262153,2097161,1073741833,32833,134217793,262657] : List ℕ).toFinset

def cubicThirtySixTwelve : Finset ℕ :=
  ([73,146,292,521,577,584,731,1042,1154,1168,1462,1627,1739,1753,2047,2084,2308,2336,
    2413,2861,2917,2924,3071,3254,3478,3506,3583,3839,3967,4031,4063,4079,4087,4091,4093,4094]
    : List ℕ).toFinset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem cubic_thirtysix_index_cover : ∀ i j : Fin 36,
    1 + 2^i.val + 2^j.val ∈ Finset.Icc 1 (2^36-2) →
    (1 + 2^i.val + 2^j.val) % 4095 ∈ cubicThirtySixTwelve →
    Nat.gcd (1 + 2^i.val + 2^j.val) (2^36-1)=1 →
    1 + 2^i.val + 2^j.val ∈ cubicThirtySixSeeds.biUnion (orbit 36) := by
  decide +kernel

theorem cubic_thirtysix_seed_cases {s : ℕ} (hs : s ∈ cubicThirtySixSeeds) :
    s=262657 ∨ s∈([521,262153,2097161,1073741833,32833,134217793] : List ℕ) := by
  simpa [cubicThirtySixSeeds,or_comm,or_left_comm,or_assoc] using hs

theorem cubic_thirtysix_seeds_units :
    ∀ s ∈ cubicThirtySixSeeds, 0 < s ∧ Nat.gcd s (2^36-1)=1 := by decide +kernel

def cubicTwelveBadRows : List (ℕ × ℕ × List ℕ) :=
  [(1,1,[0,2,4]),(11,1,[0,70,936]),(17,1693,[946,1012,1024]),(19,3696,[160,824,1224]),(37,328,[178,196,376]),(41,1,[0,70,98]),(67,1,[0,70,130]),(97,1598,[74,476,562]),(137,2939,[204,246,310])]

def cubicTwelveBad : Finset ℕ := (cubicTwelveBadRows.map Prod.fst).toFinset

theorem cubic_twelve_bad_units : ∀ r ∈ cubicTwelveBad, 0 < r ∧ Nat.gcd r 4095=1 := by decide +kernel

def cubicTwelveIndexCover (a b:ℕ) : Prop :=
  let w:=1+2^a+2^b
  Nat.gcd w (2^36-1)=1 → w%4095 ∈ cubicThirtySixTwelve ∨
    (w%4095 ≠ 0 ∧ w%4095 ∈ cubicTwelveBad.biUnion (orbit 12))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem cubic_twelve_index_cases : ∀ i j : Fin 36, cubicTwelveIndexCover i.val j.val := by
  unfold cubicTwelveIndexCover
  decide +kernel

end

section

variable {R : Type*} [CommRing R]

def packedValue (z : R) : ℕ → ℕ → R
  | 0, _ => 0
  | w+1, a => (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)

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

theorem packed_value_high (z : R) (w a : ℕ) :
    packedValue z (w+1) a = packedValue z w a + (if a.testBit w then z^w else 0) := by
  induction w generalizing a with
  | zero => simp [packedValue]
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z (w+1) (a/2) =
      ((if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)) +
        (if a.testBit (w+1) then z^(w+1) else 0)
    rw [ih, Nat.testBit_add_one, pow_succ]
    cases (a/2).testBit w <;> simp
    ring

theorem packed_value_congr (z : R) (w a b : ℕ)
    (h : ∀ i < w, a.testBit i = b.testBit i) : packedValue z w a = packedValue z w b := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2) =
      (if b.testBit 0 then 1 else 0) + z * packedValue z w (b/2)
    rw [h 0 (Nat.zero_lt_succ w), ih (a/2) (b/2) (fun i hi => by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact h (i+1) (by omega))]

theorem packed_value_mod (z : R) (w a : ℕ) :
    packedValue z w (a % 2 ^ w) = packedValue z w a := by
  apply packed_value_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

end

end MathFleet.W23.A401119
