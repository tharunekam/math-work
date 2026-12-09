import Repeated41TailAfter1979D20

/-! Four explicit obstructions beyond the original progression-search frontier.
The factor records only supply candidates. Lean verifies the complete chains,
the required primality certificates and each ordinary-supplier contradiction. -/

namespace Repeated41TailExceptionalD20
open Repeated41TailRows Repeated41Tail1913Lucas Repeated41Tail1913Certificates
open Repeated41Tail1913Structure
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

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

private theorem checked5 : ByDivisors 5 :=
  trialPrime_sound (p := 5) (by decide +kernel)

private theorem checked2129 : ByDivisors 2129 :=
  trialPrime_sound (p := 2129) (by decide +kernel)

private theorem checked11 : ByDivisors 11 :=
  trialPrime_sound (p := 11) (by decide +kernel)

private theorem checked857 : ByDivisors 857 :=
  trialPrime_sound (p := 857) (by decide +kernel)

private theorem checked1696861 : ByDivisors 1696861 :=
  certifyBits 21 1696861 6 [(2, 2), (3, 2), (5, 1), (11, 1), (857, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked5 (knownCons checked11 (knownCons checked857 knownNil))))) (by rfl)

private theorem checked104043371587201 : ByDivisors 104043371587201 :=
  certifyBits 47 104043371587201 11 [(2, 7), (3, 2), (5, 2), (2129, 1), (1696861, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked5 (knownCons checked2129 (knownCons checked1696861 knownNil))))) (by rfl)

private theorem checked52021685793601 : ByDivisors 52021685793601 :=
  certifyBits 46 52021685793601 7 [(2, 6), (3, 2), (5, 2), (2129, 1), (1696861, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked5 (knownCons checked2129 (knownCons checked1696861 knownNil))))) (by rfl)

private theorem checked7 : ByDivisors 7 :=
  trialPrime_sound (p := 7) (by decide +kernel)

private theorem checked43 : ByDivisors 43 :=
  trialPrime_sound (p := 43) (by decide +kernel)

private theorem checked47 : ByDivisors 47 :=
  trialPrime_sound (p := 47) (by decide +kernel)

private theorem checked2267 : ByDivisors 2267 :=
  trialPrime_sound (p := 2267) (by decide +kernel)

private theorem checked719 : ByDivisors 719 :=
  trialPrime_sound (p := 719) (by decide +kernel)

private theorem checked10067 : ByDivisors 10067 :=
  certifyBits 14 10067 2 [(2, 1), (7, 1), (719, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked7 (knownCons checked719 knownNil))) (by rfl)

private theorem checked503351 : ByDivisors 503351 :=
  certifyBits 19 503351 7 [(2, 1), (5, 2), (10067, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked5 (knownCons checked10067 knownNil))) (by rfl)

private theorem checked13 : ByDivisors 13 :=
  trialPrime_sound (p := 13) (by decide +kernel)

private theorem checked503 : ByDivisors 503 :=
  trialPrime_sound (p := 503) (by decide +kernel)

private theorem checked433 : ByDivisors 433 :=
  trialPrime_sound (p := 433) (by decide +kernel)

private theorem checked28579 : ByDivisors 28579 :=
  certifyBits 15 28579 2 [(2, 1), (3, 1), (11, 1), (433, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked11 (knownCons checked433 knownNil)))) (by rfl)

private theorem checked1121268487 : ByDivisors 1121268487 :=
  certifyBits 31 1121268487 3 [(2, 1), (3, 1), (13, 1), (503, 1), (28579, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked13 (knownCons checked503 (knownCons checked28579 knownNil))))) (by rfl)

private theorem checked434417855820434767471513 : ByDivisors 434417855820434767471513 :=
  certifyBits 79 434417855820434767471513 5 [(2, 3), (3, 1), (7, 1), (43, 1), (47, 1), (2267, 1), (503351, 1), (1121268487, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked7 (knownCons checked43 (knownCons checked47 (knownCons checked2267 (knownCons checked503351 (knownCons checked1121268487 knownNil)))))))) (by rfl)

private theorem checked457 : ByDivisors 457 :=
  trialPrime_sound (p := 457) (by decide +kernel)

private theorem checked2897 : ByDivisors 2897 :=
  trialPrime_sound (p := 2897) (by decide +kernel)

private theorem checked29 : ByDivisors 29 :=
  trialPrime_sound (p := 29) (by decide +kernel)

private theorem checked8179 : ByDivisors 8179 :=
  certifyBits 13 8179 2 [(2, 1), (3, 1), (29, 1), (47, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked29 (knownCons checked47 knownNil)))) (by rfl)

private theorem checked2137 : ByDivisors 2137 :=
  trialPrime_sound (p := 2137) (by decide +kernel)

private theorem checked4654387 : ByDivisors 4654387 :=
  certifyBits 23 4654387 2 [(2, 1), (3, 2), (11, 2), (2137, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked11 (knownCons checked2137 knownNil)))) (by rfl)

private theorem checked1814386872997138213 : ByDivisors 1814386872997138213 :=
  certifyBits 61 1814386872997138213 13 [(2, 2), (3, 2), (457, 1), (2897, 1), (8179, 1), (4654387, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked457 (knownCons checked2897 (knownCons checked8179 (knownCons checked4654387 knownNil)))))) (by rfl)

private theorem checked2971 : ByDivisors 2971 :=
  trialPrime_sound (p := 2971) (by decide +kernel)

private theorem checked23 : ByDivisors 23 :=
  trialPrime_sound (p := 23) (by decide +kernel)

private theorem checked251 : ByDivisors 251 :=
  trialPrime_sound (p := 251) (by decide +kernel)

private theorem checked313 : ByDivisors 313 :=
  trialPrime_sound (p := 313) (by decide +kernel)

private theorem checked7227797 : ByDivisors 7227797 :=
  certifyBits 23 7227797 2 [(2, 2), (23, 1), (251, 1), (313, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked23 (knownCons checked251 (knownCons checked313 knownNil)))) (by rfl)

private theorem checked144555941 : ByDivisors 144555941 :=
  certifyBits 28 144555941 3 [(2, 2), (5, 1), (7227797, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked5 (knownCons checked7227797 knownNil))) (by rfl)

private theorem checked867335647 : ByDivisors 867335647 :=
  certifyBits 30 867335647 3 [(2, 1), (3, 1), (144555941, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked144555941 knownNil))) (by rfl)

private theorem checked309222504868441 : ByDivisors 309222504868441 :=
  certifyBits 49 309222504868441 7 [(2, 3), (3, 1), (5, 1), (2971, 1), (867335647, 1)]
    (by decide) (by decide) (by rfl) (by rfl)
    (knownCons checked2 (knownCons checked3 (knownCons checked5 (knownCons checked2971 (knownCons checked867335647 knownNil))))) (by rfl)

/-- The ordinary chain reaches the forbidden prime 1289. -/
theorem exclude2129 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬2129 ∣ u := by
  intro h
  have p0 : Admissible 104043371587201 := ⟨checked104043371587201, by decide⟩
  have seed : 104043371587201 ∣ 4^2129 + 1 := by decide +kernel
  have o0 := L.seed _ p0 (Repeated41TailOddMultiplier.lift seed h L.odd)
  have p1 : Admissible 52021685793601 := ⟨checked52021685793601, by decide⟩
  have o1 := L.child _ _ o0 p1 (by decide +kernel)
  have p2 : Admissible 1289 := admissible_sound (by decide +kernel)
  have o2 := L.child _ _ o1 p2 (by decide +kernel)
  exact L.small _ p2 (by decide) o2

/-- The ordinary chain reaches the forbidden prime 2393. -/
theorem exclude2267 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬2267 ∣ u := by
  intro h
  have p0 : Admissible 434417855820434767471513 := ⟨checked434417855820434767471513, by decide⟩
  have seed : 434417855820434767471513 ∣ 4^2267 + 1 := by decide +kernel
  have o0 := L.seed _ p0 (Repeated41TailOddMultiplier.lift seed h L.odd)
  have p1 : Admissible 2393 := admissible_sound (by decide +kernel)
  have o1 := L.child _ _ o0 p1 (by decide +kernel)
  exact L.small _ p1 (by decide) o1

/-- The ordinary chain reaches the forbidden prime 1063. -/
theorem exclude2897 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬2897 ∣ u := by
  intro h
  have p0 : Admissible 1814386872997138213 := ⟨checked1814386872997138213, by decide⟩
  have seed : 1814386872997138213 ∣ 4^2897 + 1 := by decide +kernel
  have o0 := L.seed _ p0 (Repeated41TailOddMultiplier.lift seed h L.odd)
  have p1 : Admissible 1063 := admissible_sound (by decide +kernel)
  have o1 := L.child _ _ o0 p1 (by decide +kernel)
  exact L.small _ p1 (by decide) o1

/-- The ordinary chain reaches the forbidden prime 11. -/
theorem exclude2971 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬2971 ∣ u := by
  intro h
  have p0 : Admissible 309222504868441 := ⟨checked309222504868441, by decide⟩
  have seed : 309222504868441 ∣ 4^2971 + 1 := by decide +kernel
  have o0 := L.seed _ p0 (Repeated41TailOddMultiplier.lift seed h L.odd)
  have p1 : Admissible 11 := admissible_sound (by decide +kernel)
  have o1 := L.child _ _ o0 p1 (by decide +kernel)
  exact L.small _ p1 (by decide) o1

end Repeated41TailExceptionalD20

#print axioms Repeated41TailExceptionalD20.exclude2129
#print axioms Repeated41TailExceptionalD20.exclude2267
#print axioms Repeated41TailExceptionalD20.exclude2897
#print axioms Repeated41TailExceptionalD20.exclude2971
