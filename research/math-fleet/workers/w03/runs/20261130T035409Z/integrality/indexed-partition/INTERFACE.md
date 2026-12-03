# Indexed partition and finite polynomial parity

Project: `tharunekam/open-math-agents` only. These files are new proof tails for
one later combined helper check. They do not alter the accepted arithmetic
source, the coefficient source, the verifier, a workflow, or a remote branch.
The tails and their guards have not yet been compiled by Lean.

## Exact dependencies and assembly order

1. The complete accepted `PartitionContributionParity.lean`, source commit
   `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9`, SHA-256
   `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c`.
   Root reports its actual guarded run `46356228050` accepted all three selected
   declarations and their three exact guards. The new tail directly uses its
   Möbius exponent definition and both new exponent lemmas, together with the
   accepted weighted-divisor and MissingOddPrime declarations embedded there.
   The embedded w07 contribution definitions and finite-sum closure are also
   reused verbatim. The accepted source's existing ASSEMBLY record supplies
   their immutable same-repository provenance.
2. Root's frozen `FiniteCoefficientExpansion.lean`, SHA-256
   `8a0d98caa319d800bee602e2ce979f762e847bffcd77aa7732a2776e3bca0760`,
   and exact guard SHA-256
   `6e10ca2be30cc4b2cec6f982a12d5ca5d5be09783528e536996413806dab63d8`.
   This is independently reviewed ordinary mathematics, awaiting its first
   actual combined kernel check. Its two declaration bodies must remain exact.
3. `IndexedPartitionTail.lean` from this packet.
4. `FiniteProductParityTail.lean` from this packet.

For a standalone source, retain the first `import Mathlib`; omit only the
second dependency's identical leading import line. Preserve all dependency
bodies byte-for-byte and record that precise transformation. These tails have
no import lines and no independent runtime. Root owns assembly and any new
fixed helper profile. Existing standalone proofs need no duplicate check.

For the combined guard, append the unchanged two coefficient-expansion examples,
then `IndexedPartitionGuard.lean`, then `FiniteProductParityGuard.lean`. This
gives five new selected declarations and five exact-type guards:

| Order | Declaration in `A086811Review` | Source |
| --- | --- | --- |
| 1 | `coeff_prod_finite_monomial_sum` | Frozen coefficient dependency |
| 2 | `coeff_symmetrized_finite_product` | Frozen coefficient dependency |
| 3 | `symmetrizedContribution_filter_pos` | Indexed tail |
| 4 | `indexed_partition_contribution_weighted_sum_even` | Indexed tail |
| 5 | `finite_product_coefficient_weighted_sum_even` | Finite product tail |

All five declarations and all five named guards should produce actual allowed
axiom reports in the combined check. No result is inferred from static review.

## New statements

Write `C(J, ν, m)` for the existing
`OMA.Research.A086811.symmetrizedContribution`, and write
`μ_d(e)` for the existing `A086811Review.mobiusQuotient d e`, namely
`if e ∣ d then ArithmeticFunction.moebius (d / e) else 0`.
Every quotient here is natural-number division before any integer cast.

### Remove multiplicity zero

For any type `ι`, finite `J : Finset ι`, integer exponent function `ν`, and
natural multiplicity function `m`,

`C(J, ν, m) = C(J.filter (fun i => 0 < m i), ν, m)`.

This has no positivity, injectivity, or nonemptiness assumption. On an omitted
index, `m i = 0`, and the existing `factorCoeff_at_zero` makes both signed
factors equal to one. `Finset.prod_subset` proves the two product identities.
In particular, if every multiplicity is zero, both sides equal two.

### Indexed divisor parity

For any type `ι`, finite `J`, natural weights `w`, natural multiplicities `m`,
and natural `M, n`, assume:

- `0 < M`;
- `0 < w i` for every `i ∈ J`;
- `∑ i ∈ J, w i * m i = n`;
- `5 ≤ n`;
- every odd prime at most `n` divides `M`.

Then

`Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * C(J, μ_d ∘ w, m))`.

Weights may repeat, and multiplicities may vanish. No image of the weight map
is taken, so separate equal-weight indices retain their separate contributions.
The proof removes inactive indices from the mass sum, applies MissingOddPrime
to the positive numbers `w i * m i` on the active set, and obtains a prime
dividing none of its active weights. The active set is nonempty because its
total is at least five. Its contribution vanishes on divisors containing the
square of the chosen prime, and is invariant when the prime is inserted once
into a divisor coprime to it. The existing weighted-divisor endpoint applies.
The filtering identity transports this result back to the original index set.

### Exact finite-polynomial endpoint

For `M, n : ℕ`, assume `0 < M`, `5 ≤ n`, and odd-prime coverage through `n`.
For each divisor `d`, form the two integer polynomials

`P₊(d) = ∏ i : Fin n, ∑ k : Fin (n+1),`
`  Polynomial.monomial (((i:ℕ)+1) * (k:ℕ)) (factorCoeff (μ_d((i:ℕ)+1)) k)`

and the same product `P₋(d)` with the exponent negated. Then

`Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * (P₊(d) + P₋(d)).coeff n)`.

The exact coefficient-expansion theorem gives a finite sum over all functions
`Fin n → Fin (n+1)`. For a tuple of total degree `n`, the indexed parity theorem
applies with weights `i+1` and the tuple's natural-valued multiplicities. For
all other tuples, the explicit degree test gives zero. The existing w07
`two_dvd_sum_of_partition_expansion` swaps the finite sums and combines these
divisibility conclusions. `even_iff_two_dvd` identifies the resulting parity.

## Guards and limits

The first guard uses the exact existing contribution definition and filter.
The second and third guards spell out the conditional Möbius exponent, instead
of depending only on the new exponent alias. The final guard also spells out
both complete finite products, their natural monomial degrees, their integer
factor coefficients, and the degree-n coefficient. The source has no new
axioms or evaluation commands.

This endpoint proves parity for explicit finite integer polynomials. It does
not identify these coefficients with cyclotomic coefficients, prove the full
catalog statement, or establish nonnegativity. The cyclotomic identity remains
the separate next bridge. No work overlaps w10's concrete even-index route.

## API audit

New uses of the stable finite-set and parity APIs were checked against official
Mathlib documentation. The hosted pinned toolchain remains the final authority.

- `Finset.prod_subset` and `Finset.sum_subset` compare a subset's product/sum
  with the full set when omitted terms are one/zero:
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html
- `Finset.mul_sum` distributes the integer divisor weight into the tuple sum:
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Ring/Finset.html
- `even_iff_two_dvd` applies to integers:
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Parity.html

All number-theory API calls are direct reuse of the now accepted partition
module's interfaces. No new Möbius, valuation, coprimality, or cyclotomic API is
introduced by these tails.
