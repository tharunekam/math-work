# The binary-chain boundary

This is a formal certificate that an arithmetic relaxation is insufficient for the root problem. It is **not** a counterexample to finiteness of unitary perfect numbers.

For each natural number `a`, define

\[
S_a=\{2^j+1:1\le j\le a\}.
\]

The Lean source uses an image of `Finset.range a`, with index `j` mapped to `2^(j+1)+1`. Its cardinality is exactly `a`, all its elements are odd, and all are at least three. Its products satisfy

\[
(2^a+1)\prod_{q\in S_a}(q+1)
=2^{a+1}\prod_{q\in S_a}q.
\]

The identity is a telescoping product. Over the positive rational numbers,

\[
\prod_{j=1}^{a}\frac{2^j+2}{2^j+1}
=\prod_{j=1}^{a}\frac{2(2^{j-1}+1)}{2^j+1}
=\frac{2^{a+1}}{2^a+1}.
\]

The source proves the natural-number cross-multiplied identity directly by induction, so no division or nonzero-denominator assumptions are hidden. The empty-chain case `a=0` is also valid as an arithmetic identity. The no-bound theorem chooses `a=A+1`, hence uses only positive binary exponents.

## What this rules out

`no_uniform_binary_bound` formally states that no bound on `a` can hold for every finite set of positive odd naturals satisfying the displayed equation. Thus oddness, positivity, distinctness, the full product balance, and the binary cardinality budget are insufficient on their own. The sets grow with `a`; this does not contradict `finite_product_solutions` or fixed-binary-exponent finiteness.

## Why this is not a root counterexample

For every `a>=3`, both 3 and 9 lie in `S_a`, and `Nat.Coprime 3 9` is false. These cannot be separate maximal prime-power components of one integer. The source explicitly proves this failure of pairwise coprimality. The set also contains the nonprime 9, so it does not satisfy the hypotheses of `odd_prime_sets_eq_of_abundance_eq`.

For illustration, `a=3` gives components `{3,5,9}` and represented integer `2^3*3*5*9=1080`. The displayed equation treats 3 and 9 as separate components; the actual 3-component of 1080 is 27. Replacing the factor pair `(3+1)(9+1)=40` with the actual unitary factor `27+1=28` changes the divisor sum. No theorem in this file identifies the displayed product with the unitary divisor sum.

## Verification

`BinaryChainBoundary.receipt.json` binds the source bytes to the exact Lean 4.33.1 and pinned Mathlib environment, records the full compiler output, and audits every declared theorem's axioms. This source has no connection theorem to the upstream unitary-divisor definition and does not prove or disprove the root conjecture.
