# The deep 720-stripe cell is completely covered

The common multiplier extends the 1,431-prime baseline by 2,225 fresh ordinary primes. Every nonnegative pair in the affine source

```text
k = 804651 + 302400 u + 151200 v
l = 212400 + 302400 v
```

now has a proper divisor of `2^k 3^l m + 1`. Each new prime preserves the original scalar exponent period `1145061267962677534909440000`. Prior reductions in `stripe-720-tree-density.json` and `stripe-720-hierarchy.json` had confined every possible survivor in the coarse cell `(1131,720)` to this particular source. Closing the source therefore closes that entire coarse cell. The other 24 old residual cells require further analysis.

The 19-primary reduction leaves 43 possible positions. The ordinary finite projection certificates close 39. The last four use secondary residue planes of orders 17, 17, 23, and 29 for primary indices 34, 31, 20, and 29. The verifier checks every residue of each secondary plane, including residues already excluded before selecting new phases. All four packets share one common CRT multiplier. Other prime phases may assist an individual packet, so the verifier loads the complete common phase assignment before it checks the projections.

The least nonnegative CRT multiplier and its modulus both have 20,937 decimal digits. Their SHA256 digests are in `deep-19-complete.json`. All new divisors are smaller than this representative. The independent 84,202-prime conditional-pencil construction remains compatible: every one of its primes has a local order containing a prime outside the old period, while every prime used here has both global base orders dividing that period. The numeric representative in this receipt includes the 1,431 baseline and 2,225 new primes.

The combined construction covers at least **99.999999992746399%** of the stripe with exponents `l = 720t`. The exact rational bound uses the upward-rounded pencil uncertainty for each individual old cell, and the new zero remainder for `(1131,720)`. The latter cell alone accounts for approximately 4.18e-19 of the stripe in the earlier cellwise upper bound. The improvement over the previously published worst-cell estimate also uses separate bounds for the other 24 cells. This density is relative to the stripe.

Run `python3 stripe_720_deep19.py` for the complete projection proof, `python3 stripe_720_deep19_crt.py` for the canonical numerical multiplier, and `python3 stripe_720_deep19_bound.py` for the rational density aggregation. These are executable finite arithmetic certificates; the result here is not a new Lean theorem.
