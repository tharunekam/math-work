import Mathlib
import OptimalPrimes

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.OptimalPrimeExamples

structure Label where
  ordinary : ℕ
  squared : ℕ
  altOrdinary : ℕ
  altSquared : ℕ
deriving DecidableEq

def shift (w : Label) : ℕ := Nat.fib w.ordinary + Nat.fib w.squared^2

def arithmetic (m p : ℕ) (w : Label) : Bool :=
  decide <| 1 < w.ordinary ∧ 1 < w.squared ∧
    (Nat.fib w.ordinary%2=1 ∨ Nat.fib w.squared%2=1) ∧
    1 < w.altOrdinary ∧ 1 < w.altSquared ∧
    (Nat.fib w.altOrdinary%2=1 ∨ Nat.fib w.altSquared%2=1) ∧
    p ≠ m^2 ∧ 3 ≤ p ∧ p%2=1 ∧ 450 < m^2+shift w ∧ m^2+shift w < (m+1)^2 ∧
    p + Nat.fib w.altOrdinary + Nat.fib w.altSquared^2 = m^2 + shift w

def Verified (m p : ℕ) (labels : List Label) : Prop :=
  m.Prime ∧ p.Prime ∧ labels.length=14 ∧ (labels.map shift).Nodup ∧ labels.all (arithmetic m p)=true

def below : List Label :=
  [⟨5,3,7,9⟩,
   ⟨6,4,8,9⟩,
   ⟨8,6,11,9⟩,
   ⟨14,6,17,3⟩,
   ⟨5,8,17,4⟩,
   ⟨8,8,17,5⟩,
   ⟨18,8,19,3⟩,
   ⟨5,10,19,4⟩,
   ⟨8,10,19,5⟩,
   ⟨18,10,20,3⟩,
   ⟨20,2,5,11⟩,
   ⟨20,3,6,11⟩,
   ⟨20,4,7,11⟩,
   ⟨20,12,23,3⟩]

theorem below_fourteen : Verified 13873 192458969 below := by
  exact ⟨A154258.OptimalPrimes.p13873, A154258.OptimalPrimes.p192458969, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms below_fourteen

def above : List Label :=
  [⟨7,12,5,3⟩,
   ⟨8,12,6,4⟩,
   ⟨11,12,8,6⟩,
   ⟨23,3,20,9⟩,
   ⟨23,4,5,11⟩,
   ⟨23,5,8,11⟩,
   ⟨25,3,24,11⟩,
   ⟨25,4,5,13⟩,
   ⟨25,5,8,13⟩,
   ⟨26,3,24,13⟩,
   ⟨5,14,26,2⟩,
   ⟨6,14,26,3⟩,
   ⟨7,14,26,4⟩,
   ⟨29,3,26,15⟩]

theorem above_fourteen : Verified 257141 66121514621 above := by
  exact ⟨A154258.OptimalPrimes.p257141, A154258.OptimalPrimes.p66121514621, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms above_fourteen

end A154258.OptimalPrimeExamples
