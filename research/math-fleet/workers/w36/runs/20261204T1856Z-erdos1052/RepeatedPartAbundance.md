# Uniform abundance bound for repeated odd components

## Exact result

`RepeatedPartAbundance.lean` proves the following statement over the rationals. For a finite set s of distinct natural bases, if every p in s is odd and at least 3, and every assigned exponent e(p) is at least 2, then

\[
\prod_{p\in s}\left(1+\frac1{p^{e(p)}}\right)<\frac43.
\]

The finset supplies distinctness. Primality is not required, so the theorem applies directly to a set of repeated odd prime bases once that set has been extracted from a factorization. The empty set is included: its product is 1.

Main declaration:

```lean
MathFleet.W36.Abundance.repeated_part_abundance_lt_four_thirds
```

## Proof

For x>0, a rational calculation gives

\[
\frac{4x}{3x+1}\left(1+\frac1{(2x+1)^2}\right)
\leq\frac{4(x+1)}{3x+4}.
\]

After multiplying positive denominators, the difference reduces to a positive multiple of x²+1. Induction therefore proves, for every natural r,

\[
\prod_{i=0}^{r-1}\left(1+\frac1{(2i+3)^2}\right)
\leq\frac{4(r+1)}{3r+4}<\frac43.
\]

An arbitrary finite index set is contained in a finite initial interval. Since all factors are at least 1, its product is at most that interval's product. Every odd natural p≥3 is uniquely of the form 2i+3, with i=(p−3)/2. Reindexing by this injective map gives the square-exponent estimate for an arbitrary finite set of odd bases. Finally p≥3 and e(p)≥2 imply p²≤p^{e(p)}, hence the reciprocal factor for e(p) is no greater than the square-exponent factor.

The code establishes the displayed cardinality-sensitive bound for initial intervals. For a general finset it uses a containing interval to obtain the strict 4/3 bound; it does not separately claim a general cardinality-sensitive bound with r=s.card.

## Consequences proved in the same file

For every a≥1, the binary factor satisfies 1+2⁻ᵃ≤3/2. Therefore if all odd exponents are at least 2,

\[
\left(1+\frac1{2^a}\right)
\prod_{p\in s}\left(1+\frac1{p^{e(p)}}\right)<2.
\]

This is `binary_times_repeated_abundance_lt_two`.

Given positive exponents and the exact complete rational balance

\[
\left(1+\frac1{2^a}\right)
\prod_{p\in s}\left(1+\frac1{p^{e(p)}}\right)=2,
\]

`exists_simple_component_of_rational_balance` proves that some p in s has e(p)=1. Its proof assumes that every exponent differs from 1, combines this with positivity to obtain exponents at least 2, and contradicts the strict bound above.

## Scope and integration

The file does not import the open Erdős 1052 theorem. It contains no claim that the upstream root has been solved. Its final consequence is a theorem about the explicitly displayed rational product; applying it to `Erdos1052.IsUnitaryPerfect n` requires the independently proved unitary divisor product formula, prime-power factorization, evenness, and the associated rational balance.

This result gives a uniform bound on one contribution to the product and forces the existence of a simple odd component. It gives no uniform upper bound on a, on the number of simple components, or on the full set of unitary perfect numbers. The source argument and these limitations were recorded before formalization in `GlobalStrategy.md`; no external result or unverified literature claim is used in the Lean proof.

## Verification

The accompanying `RepeatedPartAbundance.receipt.json` records the exact source hash, Lean 4.33.1 command, pinned Formal Conjectures and Mathlib commits, full compiler output, and axiom reports for all eight declarations. This is a helper-file compilation receipt, not the official checker receipt for a completed `OMA.solution`.
