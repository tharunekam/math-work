# Every larger total for targets at least 6,310,712,125

For every integer m≥6,310,712,125 and every integer c>m, some exact c-edge-coloring of the countably infinite complete graph has no infinite induced complete subgraph using exactly m colors. The [preceding bound](reduced-band.md) covers m≥32,188,945,707. We treat the interval below that endpoint. The [occupied-label estimate](../affine-grid/direction-cycle/occupancy-800.md) proves the result for c≥800m throughout the interval, since its lower target cutoff is 8,378,372.

Suppose m<c≤800m and put g=c−m. The product of 809,811,821,823 and 827 equals 366,621,455,890,259 and exceeds 800·32,188,945,707. Choose a prime a in this list which does not divide g. Apply the [common-shift sieve and finite-plane coloring](field-directions.md) using W=9,216, and choose b among the last W integers at or below floor((c−2)/a).

In the cyclic sieve now take the seven primes through 17 and sum worst residue-class losses over every prime 17<p<827. There are 136 such primes. Across the full period of 510,510 starts the lower bound on surviving indices has minimum eight, first attained at start 241,610. At that start there are 1,662 wheel candidates and at most 1,654 further exclusions. The maximum lower bound is 52. Thus we may choose b with L=ab−g coprime to a!. Put r=c−1−ab, so 1≤r≤aW.

Take q=7,621,633, a prime equal to 827W+1. Its square exceeds 32,188,945,707 and b<800m/a<m. With M=827(q+W)+2=6,310,712,125 we have L≥M−1−827W=827q+1>aq. For each of the five primes a, the integer (a−800)M−a(aW+1) is positive, hence L≥m−1−aW>800m/a>b. The field construction therefore yields the required exact coloring.

Run `node occupancy-field-bound.mjs` in this directory. It executes the far arithmetic, all sieve windows, direct counts at six starts, primality tests, the product check and all endpoint margins. The [recorded results](occupancy-field-bound.json) give the exact counts. The infinite quantifiers follow from the two linked proofs. Native Lean formalization is pending.
