# Partition-contribution parity: fixed interface

Project: `tharunekam/open-math-agents`. This module composes the accepted w03
arithmetic helpers with the pinned w07 symmetrized partition algebra. It does
not copy or modify w10's active coefficient/divisor integration.

## New mathematical statement

Let `J` be a finite set of positive occupied part sizes and `m e > 0` their
multiplicities. Suppose `sum (e*m e) = n`, `n >= 5`, `M > 0`, and every odd prime
at most `n` divides `M`. Define the extended Möbius quotient by

`mobiusQuotient d e = if e divides d then moebius (d/e) else 0`.

The new endpoint is:

```lean
theorem partition_contribution_weighted_sum_even
    (M n : ℕ) (J : Finset ℕ) (m : ℕ → ℕ)
    (hM : 0 < M)
    (hparts : ∀ e ∈ J, 0 < e)
    (hmult : ∀ e ∈ J, 0 < m e)
    (hsum : (∑ e ∈ J, e * m e) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun e => mobiusQuotient d e) m)
```

It assumes neither a divisor partition nor a coefficient-pairing equality.
There is no squarefree-modulus hypothesis, no `4 | M` hypothesis, and no
single prime required to avoid the parts of every partition. The prime can
depend on `J,m`.

Two new arithmetic lemmas supply the only pointwise hypotheses needed:

1. For prime `p`, positive `e`, `p` not dividing `e`, and `p` not dividing `u`,
   `mobiusQuotient (p*u) e = -mobiusQuotient u e`.
2. For prime `p`, positive `e`, `p` not dividing `e`, and `p^2 | d`,
   `mobiusQuotient d e = 0`.

The guard will expand the extended quotient as the literal conditional on
divisibility and use root-qualified references. This fixes the intended
Möbius function and natural-number quotient independently of the new alias.

## Proof composition

Apply `A086811Review.exists_odd_prime_not_dvd_parts` to the positive family
`e ↦ e*m(e)` indexed by `J`. Its sum is exactly `n`. The resulting odd prime
`p <= n` divides none of those products, hence divides none of the part sizes.
The modulus coverage hypothesis gives `p | M`.

For a part not divisible by `p`, coprimality shows `e | p*u` iff `e | u`.
In the divisor case `(p*u)/e = p*(u/e)` and `p` is coprime to `u/e`.
Multiplicativity of the Möbius function and its value `-1` at primes give the
sign change. In the other case both extended values are zero.

If `p^2 | d`, coprimality of `p^2,e` leaves `p^2 | d/e` whenever `e | d`.
That quotient is not squarefree, so its Möbius value is zero. For nondividing
parts, the definition already returns zero.

The total `n >= 5` ensures `J` is nonempty. Choose one occupied part and use
w07's `symmetrizedContribution_eq_zero` to remove every higher-valuation
divisor. Use `symmetrizedContribution_sign_flip` to identify the `u,p*u`
contributions. The accepted `weighted_divisor_sum_even` then proves the
endpoint. No gcd, lcm, or prime-valuation apparatus is needed.

Independent ordinary-mathematical interface review by
`/root/integrality_review` and `/root/github_triage` confirmed this composition.
That review does not establish Lean elaboration or kernel success.

## Immutable dependencies

All four component files in `components/` are exact source bytes. The standalone
assembly removes only each initial import line, preserves every remaining byte,
adds inert boundary comments, and appends the new tail. A new composition must
compile its dependencies; it does not create new credit or a separate standalone
rerun for their unchanged theorems.

| Component | Immutable commit | Full source SHA256 |
| --- | --- | --- |
| w03 `WeightedDivisorParity.lean` | `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f` | `0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a` |
| w03 `MissingOddPrime.lean` | `d06251525cb5d593b7674485f152f2745f2ec46b` | `b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37` |
| w07 `ParityPairing.lean` | `0645beacff0bcb7bdd1b0f75597edfd59225ac83` | `d3b204b9b6fe8c2dc2cc8b9c8ccea470d82c4c7bae80817f85807fbdce956442` |
| w07 `PartitionAlgebra.lean` | `0645beacff0bcb7bdd1b0f75597edfd59225ac83` | `09fc91f667712ca8798f4b1e64404c7da7a1882c928c60c8964bd991a8db16cd` |

The w03 files are under
`research/math-fleet/workers/w03/runs/20261130T035409Z/integrality/`.
The w07 files are under `research/math-fleet/workers/w07/verification/`.
`ASSEMBLY.json` will bind their raw and embedded-body hashes and source ranges.

## Existing endpoints to reuse after this module

At w07 commit `0645beacff0bcb7bdd1b0f75597edfd59225ac83`:

- `PartitionAlgebra.lean` already supplies
  `OMA.Research.A086811.two_dvd_sum_of_partition_expansion`. Apply it to the
  weighted contribution; finite-sum distribution handles the fixed `M/d`
  factor. Do not write a duplicate finite-sum closure theorem.
- `WeightedNormalization.lean` already supplies `two_mul_weightedAverage` and
  `weightedAverage_is_int_of_even_numerator`.
- `CyclotomicBridge.lean` supplies the exact cast/normalization interfaces
  `scaledCyclotomic_eq_weightedAverage` and
  `scaledCyclotomic_is_int_of_even_numerator`. Their source presence and
  compiler evidence are separate facts; the owner is following their hosted
  verification.

The remaining coefficient interface is still substantive:

`cyclotomicPair n q d = sum over partitions of n, partitionContribution d`.

It needs the normalized index-one sign convention, removal of `q > n`, and
the finite coefficient-product expansion. This module supplies the parity of
each partition term; it does not claim that expansion is formalized.

## Nonoverlap with the live w10 route

At w10 commit `54d57de0e84c153db614f43c6623c4ae05bd8203`,
`research/math-fleet/workers/w10/runs/20261130T040152Z/helper-checks/a086811/batch3/IntegrationTail.lean`
defines `OMA.Research.A086811.NumeratorParity.two_dvd_cyclotomic_numerator`.
That concrete polynomial route assumes `4 | M`, an odd prime `ell | M` with
`ell^2` not dividing `M`, and `n < 2*ell`. Its final general-M rational bridge
is the recorded active next step. Those files, lemmas, and runtime remain
untouched here.

The new partition module addresses the complementary all-index route from
w03's reviewed proof, Sections 3–4, committed at
`0a3466d4448923284b8f5b098284a66a3a8963fd` in
`research/math-fleet/workers/w03/runs/20261130T032216Z/integrality/REVIEW.md`.
The source inventory from the same-repository audit is separately recorded in
`lean-execution-plan/bridge-interface-audit/SOURCES.json`.

No complete integrality-conjunct, nonnegativity, catalog-acceptance, or novelty
claim follows from this isolated module. Exact `n=2,3,4` handling and the
coefficient expansion remain separate owner work.
