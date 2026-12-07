# Nineteen independent obstructions in the stage-16 progressions

For each of the 19 positive exponent pairs in `stripe-720-nineteen-obstructions.json`, write `Fᵢ = 2^kᵢ 3^lᵢ`. For every multiplier in either the linear or the centered power progression, the 19 integers `1+Fᵢm` are pairwise coprime. Thus a finite covering by divisors on a refinement retaining all existing residues requires at least 19 distinct extra primes, without restriction on their sizes or image orders.

For each pair, the checker reduces `1+Fᵢm` at all 166,289 old primes for both sets of multiplier residues, verifies that each residue is nonzero, and checks the SHA-256 digests of both ordered tables. It next computes all 171 positive absolute differences `|Fᵢ−Fⱼ|` and authenticates their digest. Their prime support is contained in `6∏p`, where the product includes the entire old roster. The product has 1,053,662 decimal digits. To establish containment without factoring large differences, compute that product modulo the product of all differences and repeatedly remove the gcd from each difference until the residual is 1. A common divisor of `1+Fᵢm` and `1+Fⱼm` divides the difference of their cross-products, namely `Fⱼ−Fᵢ`. Hence a common prime would be an old roster prime, 2, or 3. The residue audit excludes the old primes, and both 2 and 3 divide every coefficient.

The lower bound is attained for this finite witness set. The certificate supplies 19 distinct new primes greater than 5,000,000, one multiplier residue and one compatible centered-root residue per pair. The replay proves primality by exact trial division, checks each new prime is absent from the old roster, checks the power congruence with the actual centered degree, and checks divisibility of its designated value. CRT makes the 19 congruences simultaneous with every old residue. An arbitrarily large representative ensures all these divisors are proper. This covers these particular 19 pairs only.

There is a stronger statement for the linear progression. Let `m=a'+A't` be any subprogression fixing the old multiplier residues, with at most 18 distinct primes dividing `A'` outside the old roster and 2,3. For each newly fixed prime, at most one of the 19 numbers `1+Fᵢa'` is divisible by it, by pairwise coprimality. Choose an index missed by all such extra divisors. Then `gcd(1+Fᵢa',FᵢA')=1`. Dirichlet's theorem gives arbitrarily large prime values along the subprogression, hence arbitrarily large counterexamples to a universal claim throughout it. This Dirichlet conclusion uses the linear dependence on `t`; for the centered power family the finite-prime obstruction above remains valid.

```bash
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_full_progression_obstruction.mjs --pairwise /tmp/w74-7735.json
```

The checker shares the independently authenticated stage-16 modulus, root and multiplier input with the original ten-witness audit. It validates every integer remainder and supported difference. This 19-witness packet is an exact computational proof; the general single-witness Dirichlet implication is formalized separately in `Stripe720FullProgressionObstruction.lean`.
