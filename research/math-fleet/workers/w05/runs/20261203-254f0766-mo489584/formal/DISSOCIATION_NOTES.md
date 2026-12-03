# Finite-system experiments and their mathematical scope

These experiments were performed while independently testing the proposed
dissociation bridge. They are exploratory Python results, not Lean certificates.
The finite Apéry proof subsequently supplied by the theory agent and reviewed
in `STRUCTURAL_REVIEW.md` establishes the finite dissociation statement on paper.

## Exhaustive finite checks

`dissociation-experiment.json` records all 8,192 finite sets contained in
`{1,...,14}` and containing 1. The original computational horizon was
`2*maxCoin^2+maxCoin`. Seventy-nine sets had unique shortest representations
through that horizon; none had two distinct subsets with the same sum.

`dissociation-finite-20.json` records all 524,288 finite sets contained in
`{1,...,20}` and containing 1. Of these, 523,429 had a subset-sum collision. Each
such set was checked through `(maxCoin−1)^2`; none retained unique shortest
representations throughout that interval.

The threshold `(M−1)^2` is sufficient for all positive totals for a finite
system with maximum M. The complete independent modulo-pigeonhole proof is in
Section 2 of `STRUCTURAL_REVIEW.md`. Thus this is a mathematically bounded finite
test, subject to trusting the Python implementation. It still supplies no
kernel certificate or information about untested infinite systems.

## Avoid strengthening dissociation to superincreasing denominations

The finite system `{1,6,8,12}` has unique shortest representations, but the last
coin 12 is smaller than `1+6+8=15`. Therefore superincreasing order is stronger
than the finite dissociation theorem and is not a valid conclusion here.

An independent all-n description is available. With maximum coin 12, the
positive deficits are 11,6,4. The twelve sums

`4a+6b+11c`, with `0≤a≤2`, `0≤b≤1`, `0≤c≤1`,

have different residues modulo 12. Every deficit representation can be reduced
to one of these by the replacements `3·4=12`, `2·6=12`, and
`2·11=12+4+6`; each replacement removes a positive multiple of 12. Consequently
each minimal attainable deficit in a residue class has a unique factorization.
The corresponding coin representation is feasible for every total at least
23; totals below 23 can be checked directly. Equivalently, the finite threshold
test through 121 establishes the same fact.

This set fails the root's ratio condition immediately, since its second coin
is 6>2. Its largest element also makes the formal unbounded-gap condition
vacuous, so it must not be presented as an example satisfying the full root
hypotheses.

## Infinite-system limit

The finite Apéry theorem cannot be applied to a truncation of an infinite coin
set merely because the infinite set has UniqueSSR. A higher coin may repair a
tie in the truncation. The reviewed maximum principle avoids this mistake:
it proves dissociation for an unbounded system only after **separately assuming
unbounded shortest lengths**. The current research does not derive that extra
hypothesis from the root conditions.
