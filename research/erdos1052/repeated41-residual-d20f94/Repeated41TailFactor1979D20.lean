import Repeated41Tail1979D20

/-! Rule out the first index left by the 1979 divisor bound. The 21-digit
prime factor is listed in FactorDB record 1100000000002194955. Every
primality, power and divisibility assertion here is checked in Lean. -/

namespace Repeated41TailFactor1979D20

set_option maxRecDepth 8192

open Repeated41TailRows Repeated41Tail1913Lucas Repeated41Tail1913Certificates
open Repeated41Tail1913Structure

private theorem certifyBits (bits p a : Nat) (fs : List (Nat × Nat)) (hp : 1 < p) (bound : p < 2^bits)
    (factored : factorProduct fs = p-1) (ret : powLoop p a bits (p-1) = 1)
    (known : ∀ f ∈ fs, ByDivisors f.1)
    (proper : fs.all (fun f => decide (powLoop p a bits ((p-1)/f.1) ≠ 1)) = true) : ByDivisors p := by
  have small : p-1 < 2^bits := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound
  apply scalarLucas p a hp ((powLoop_correct p a bits (p-1) small).symm.trans ret)
  intro q prime divides
  obtain ⟨f, hf, eq⟩ := factorMember naturalFactorRules prime fs known (factored.symm ▸ divides)
  have neq := of_decide_eq_true ((List.all_eq_true.mp proper) f hf)
  have hdiv : (p-1)/f.1 < 2^bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  rw [powLoop_correct _ _ _ _ hdiv,eq] at neq
  exact neq


private theorem checked2 : ByDivisors 2 :=
  trialPrime_sound (p := 2) (by decide +kernel)

private theorem checked3 : ByDivisors 3 :=
  trialPrime_sound (p := 3) (by decide +kernel)

private theorem checked829 : ByDivisors 829 :=
  trialPrime_sound (p := 829) (by decide +kernel)

private theorem checked1979 : ByDivisors 1979 :=
  trialPrime_sound (p := 1979) (by decide +kernel)

private theorem checked19 : ByDivisors 19 :=
  trialPrime_sound (p := 19) (by decide +kernel)

private theorem checked5 : ByDivisors 5 :=
  trialPrime_sound (p := 5) (by decide +kernel)

private theorem checked89 : ByDivisors 89 :=
  trialPrime_sound (p := 89) (by decide +kernel)

private theorem checked409 : ByDivisors 409 :=
  trialPrime_sound (p := 409) (by decide +kernel)

private theorem checked5153 : ByDivisors 5153 :=
  trialPrime_sound (p := 5153) (by decide +kernel)

private theorem checked28136152951 : ByDivisors 28136152951 :=
  certifyBits 35 28136152951 3 [(2, 1), (3, 1), (5, 2), (89, 1), (409, 1), (5153, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked5 (knownCons checked89 (knownCons checked409 (knownCons checked5153 knownNil)))))) (by rfl)

private theorem checked6415042872829 : ByDivisors 6415042872829 :=
  certifyBits 43 6415042872829 2 [(2, 2), (3, 1), (19, 1), (28136152951, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked19 (knownCons checked28136152951 knownNil)))) (by rfl)

private theorem checked252587078442657646537 : ByDivisors 252587078442657646537 :=
  certifyBits 68 252587078442657646537 7 [(2, 3), (3, 1), (829, 1), (1979, 1), (6415042872829, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked829 (knownCons checked1979 (knownCons checked6415042872829 knownNil))))) (by rfl)

/-- A prime above the trillion cutoff forces the forbidden ordinary prime 29. -/
theorem exclude1979 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬1979 ∣ u := by
  intro h
  have hprime : Admissible 252587078442657646537 := ⟨checked252587078442657646537, by decide⟩
  have hdiv : 252587078442657646537 ∣ 4^1979 + 1 := by
    set_option exponentiation.threshold 2000 in decide +kernel
  have hroot := L.seed _ hprime (Repeated41TailOddMultiplier.lift hdiv h L.odd)
  have small : Admissible 29 := admissible_sound (by decide +kernel)
  exact L.small 29 small (by decide) (L.child _ 29 hroot small (by decide +kernel))

end Repeated41TailFactor1979D20

#print axioms Repeated41TailFactor1979D20.exclude1979
