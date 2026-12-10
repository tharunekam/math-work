# From numeric survivors to the application interface

Session `sess-20261210-010820-87e9`; interface review at `7deb1658f209db8a33bc73fba6db1012f2fa4f67`. This is an assembly note, not a compiled joint theorem, a claim on another session's files, or evidence of upstream acceptance.

| Existing declaration | File | Git blob at review |
| --- | --- | --- |
| coreSeeds_nodup, coreSeeds_length_lower, coreSeeds_safe | [SunCoreSurvivorsA639](https://github.com/tharunekam/math-work/blob/7deb1658f209db8a33bc73fba6db1012f2fa4f67/lemmas/SunCoreSurvivorsA639.lean) | `ff34714f10366d619a70e8034de4ef64ca12eb01` |
| Counted, counted_positive_residuals | [SunPrimeOrderApplication062e](https://github.com/tharunekam/math-work/blob/7deb1658f209db8a33bc73fba6db1012f2fa4f67/lemmas/SunPrimeOrderApplication062e.lean) | `19b46c56066f4934e7cd3e4648457f7eabf3978c` |
| lift_avoids_of_avoids, at_most_one_bad_digit | [SunDigitArithmeticA62e](https://github.com/tharunekam/math-work/blob/7deb1658f209db8a33bc73fba6db1012f2fa4f67/lemmas/SunDigitArithmeticA62e.lean) | `310faee71e2fbc7cc520513837dfb358edee5799` |
| mem_rows_iff | [SunPrimeTableTransportA639](https://github.com/tharunekam/math-work/blob/7deb1658f209db8a33bc73fba6db1012f2fa4f67/lemmas/SunPrimeTableTransportA639.lean) | `30ceb858e9a5cac7239f00288d944b02322ef55e` |
| original_schedule_eligible | [SunDigitArithmeticDataA62e](https://github.com/tharunekam/math-work/blob/7deb1658f209db8a33bc73fba6db1012f2fa4f67/lemmas/SunDigitArithmeticDataA62e.lean) | `09101aa13e5d37848fab19cbea9d0891da3985f8` |
| numeric_survivors | [SunPeelingIntegration87e9](https://github.com/tharunekam/math-work/blob/7deb1658f209db8a33bc73fba6db1012f2fa4f67/lemmas/SunPeelingIntegration87e9.lean) | `5ee70c1dec61a618da41c01d2226855bed9776fd` |

## Keep the same witnesses

Fix an arbitrary prime-indexed assignment `f`. Take the actual list `coreSeeds f` without sorting or deduplication. The two lifting properties match the one-step proofs by argument order; for coprimality the consumer turns the gcd equality into `Nat.Coprime` by unfolding its definition if required. All classes are normalized modulo the individual row modulus.

The numerical conclusion supplies a single list, lower bound, no-duplicates proof, and a boundedness-and-avoidance statement for each member. The application uses that very same list with the first two proofs swapped. For a prime-order row membership proof, `mem_rows_iff.mpr` transports back to the peeling rows. There is no map on the list and no discarded coordinate or row. Shift by two only in the later residual application.

## Candidate consumer proof

Use this pattern only after authenticating the exact upstream module closures together with the Mathlib dependency set. It is not covered by the pure Lean integration verifier.

```lean
example : SunPrimeOrderApplication062e.Counted
    SunPeelingCertificateA639.period SunPeelingCertificateA639.survivorLowerBound := by
  intro f
  have keep : SunPeelingIntegration87e9.PreserveLift := by
    intro m N b t r hm hb
    exact SunDigitArithmeticA62e.lift_avoids_of_avoids (t := t) hm hb
  have one : SunPeelingIntegration87e9.UniqueLift := by
    intro N q d b r t u hd hdN gcd ht hu htbad hubad
    have cop : Nat.Coprime q (N / d) := gcd
    exact SunDigitArithmeticA62e.at_most_one_bad_digit
      (b := b) (r := r) hd hdN cop ht hu htbad hubad
  obtain ⟨xs, lower, distinct, okay⟩ :=
    SunPeelingIntegration87e9.numeric_survivors keep one f
      (SunCoreSurvivorsA639.coreSeeds f)
      (SunCoreSurvivorsA639.coreSeeds_nodup f)
      (SunCoreSurvivorsA639.coreSeeds_length_lower f)
      (SunCoreSurvivorsA639.coreSeeds_safe f)
  refine ⟨xs, distinct, lower, ?_⟩
  intro b hb
  obtain ⟨bound, avoids⟩ := okay b hb
  refine ⟨bound, ?_⟩
  intro row hr
  exact avoids row ((SunPrimeTableTransportA639.mem_rows_iff row).mpr hr)
```

The application still needs α = 1 or α = 4 and its strict size premise. Its prime conclusion covers only 7 ≤ p ≤ 9239 with p ≡ 3 modulo 4; the prime 3 has a separate obligation. Even a successful joint check of this adapter would not rule out larger prime obstructions, cover all smaller inputs, or settle the registered H2 or conjecture.

## Module identity and compatibility

Use one defining `lemmas.SunPeelingCertificateA639` and the pinned a639 declaration-free flat import. Use the same flat module identities for the two a62e decoders and the numerical eligibility dependency as in the integration manifest. The a62e suffix API separately takes a list of radices; this integration routes a list of original deletion steps by length and then projects the first coordinate. Both call the original a62e decoder. No theorem requires the two history-value functions to be definitionally equal. Preserve the original sieve attribution of 91c7b2 and the existing a639, a62e, 062e and W105 scopes.
