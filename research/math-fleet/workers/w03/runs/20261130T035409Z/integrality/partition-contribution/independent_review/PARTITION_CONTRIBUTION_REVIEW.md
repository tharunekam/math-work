# Independent review: partition contribution parity

## Verdict

**PASS for ordinary mathematical correctness, exact statement scope, and static preparation for a guarded Lean run.** No blocking defect was identified in the new arithmetic tail. The assembled file has not been compiled by this reviewer, so this review does not assert kernel acceptance. A successful actual run must still compile the exact source and original guard and report all six source/guard axiom records under the established allowed-axiom policy.

The reviewer did not implement or modify the new source, guard, assembly, runtime, or proof dependencies. The review is confined to `tharunekam/open-math-agents` artifacts and public mathematical API documentation. It makes no full integrality-conjunct, nonnegativity, catalog-acceptance, or novelty claim.

## Exact artifact identities

| Artifact | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| `PartitionContributionParity.lean` | 28103 | `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c` | `015be35ffc33f8cecf24ac7998daf28d86ef3d9e` |
| `PartitionContributionParityGuard.lean` | 1243 | `c17c994d75a6262a13e035bd315cbbdbd9e019e205cc71285e0c164b6b6355b2` | `bb93ea6fe8fd6892658f058533d93438af362b44` |
| `PartitionContributionTail.lean` | 5218 | `df4d5a9f5ee7efb2eca83f45b7289f4d592ceaa27191ec16e2971508215c3ace` | See JSON review |

The new public statements are `A086811Review.mobiusQuotient_mul_prime`, `A086811Review.mobiusQuotient_eq_zero_of_sq_dvd`, and `A086811Review.partition_contribution_weighted_sum_even`.

## Preserved dependency bodies

The reviewer independently recomputed SHA256 and Git blob hashes for each component, removed exactly the declared initial import line, compared the resulting bytes to the declared source interval, and checked byte lengths and first-line offsets. All four comparisons passed.

| Component | Immutable same-repository commit | SHA256 |
| --- | --- | --- |
| `WeightedDivisorParity.lean` | `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f` | `0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a` |
| `MissingOddPrime.lean` | `d06251525cb5d593b7674485f152f2745f2ec46b` | `b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37` |
| `ParityPairing.lean` | `0645beacff0bcb7bdd1b0f75597edfd59225ac83` | `d3b204b9b6fe8c2dc2cc8b9c8ccea470d82c4c7bae80817f85807fbdce956442` |
| `PartitionAlgebra.lean` | `0645beacff0bcb7bdd1b0f75597edfd59225ac83` | `09fc91f667712ca8798f4b1e64404c7da7a1882c928c60c8964bd991a8db16cd` |

All bytes outside those four bodies and the exact new tail consist of one top-level `import Mathlib`, whitespace, and inert boundary/status comments. The final tail is byte-identical to its separate file. No extra executable section, local axiom, `sorry`, `admit`, unsafe definition, metaprogramming command, syntax override, or option override was found. The accepted w03 components retain their actual-run identities; their previous acceptance is not treated as acceptance of the new composition.

## Mathematical check

The extended exponent is the integer `mu(d/e)` when the positive natural `e` divides `d`, and zero otherwise. The quotient is natural division before evaluation of the arithmetic function.

For a prime `p` avoiding both `e` and `u`, coprimality proves `e | p*u` exactly when `e | u`. In the divisor case, positivity of `e` and the exact factorization give `(p*u)/e=p*(u/e)`. Coprimality descends to `u/e`; multiplicativity and `mu(p)=-1` prove the asserted sign reversal. In the nondivisor case both extended values vanish. The off-divisor branch is essential and is handled explicitly.

If `p^2 | d`, `p` avoids `e`, and `e | d`, write `d=e*k`. Coprimality of `p^2` and `e` forces `p^2 | k`. A squarefree natural cannot have a prime-square divisor, so `mu(k)=0`. Exact division identifies `k=d/e`. The nondivisor branch again vanishes by definition. The case `d=0` is harmless; the argument proves nonsquarefreeness of its quotient as well.

For the endpoint, occupied parts `e` and multiplicities `m(e)` are both positive, with weighted total `n>=5`. Apply the accepted missing-prime theorem to the finite indexed family `e*m(e)`. The prime supplied for that family is odd, at most `n`, and divides no family member. In particular it divides no occupied `e`; the stronger product-avoidance condition introduces no additional premise. Coverage of all odd primes up to `n` in the positive modulus `M` therefore gives `p | M`.

The occupied set is nonempty because its total is at least five. Choosing any occupied part provides the strictly positive multiplicity required by the unchanged contribution-zero lemma. Thus every term at a divisor containing `p^2` vanishes. For a divisor avoiding `p`, the exponent vector changes sign coordinatewise under multiplication by `p`; the two products in the unchanged symmetrized contribution exchange places. Its value is therefore preserved. These are precisely the zero and pairing hypotheses of the accepted `weighted_divisor_sum_even` theorem. Oddness of `p` supplies the even factor there.

This establishes the endpoint for arbitrary positive `M` satisfying the stated prime coverage. The argument does not assume that `M` is squarefree, that `p` occurs exactly once, that `4 | M`, or that one prime works uniformly for every partition. Values of `m` outside the finite occupied set are irrelevant. There is no claim for total below five.

## Guard and API check

All three raw guard examples retain the source quantifiers and hypotheses. They expand the Möbius conditional literally and use fully qualified `Nat.Prime`, `ArithmeticFunction.moebius`, `Nat.divisors`, `Even`, and the pinned symmetrized-contribution definition. The weighted term explicitly casts the natural quotient `M/d` to the integers. The guard adds no weaker surrogate, extra conclusion premise, alternate arithmetic function, or additional axiom.

The new proof terms were compared to current official documentation for [coprimality](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Coprime.html), [exact natural division](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Div/Basic.html), [coprime divisibility](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/GCD/Basic.html), [Möbius values](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html), [multiplicative arithmetic functions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Defs.html), and [natural squarefreeness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Squarefree.html). The documented argument orders and result types agree, including the gcd-equals-one argument to `map_mul_of_coprime` and the positive-divisor premise of `div_eq_of_eq_mul_right`. These current references are API preparation, not evidence of elaboration at the pinned runtime.

## Remaining proof boundary

This helper proves parity of an individual occupied partition's weighted divisor contribution. The complete coefficient-product expansion, the link to the cyclotomic coefficient, removal of the auxiliary prime above the degree, low-degree cases, and final rational normalization remain separate obligations for the formal catalog result. Nonnegativity remains separate as well. Runtime/profile acceptance is reviewed in a separate packet; this document does not authorize or attest a remote run by itself.
