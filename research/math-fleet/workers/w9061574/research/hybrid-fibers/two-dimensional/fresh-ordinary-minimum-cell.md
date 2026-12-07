# Sharp minimum square step using the fresh ordinary prime pool

Among the 3,295 unallocated ordinary primes through 5,000,000, the least positive H for which adjustable prime phases can cover an entire translated square class (k,l)=(a+Hu,b+Hv) is **H=1,426**. The result holds uniformly for every fixed anchor (a,b). It permits arbitrary intercepts for every one of the 3,295 rows. The prime 1,427 has joint order 1,426 and attains the bound by prescribing its multiplier phase at the anchor. Its order uses only ordinary primes, so the required residue has a root of the old degree whose factors are 41 and the other designated high primes.

For (a+Hu,b+Hv), a row of joint order e either does not meet this cell or gives a congruence in (u,v) of density 1/n where n=e/gcd(e,H). Its direction modulo each q|n is fixed by 2^(e/q) and 3^(e/q) modulo the supplier prime. Arbitrary low phases and arbitrary translations do not increase any of these bounds.

First screen the summed masses using gcd(e,H)=∑_{d|gcd(e,H)}φ(d), rounding 1/e upwards in 48-bit fixed point. Of H=1 through 1,425 only 713, 888, 1,036, 1,058, 1,110, 1,147, 1,332, 1,380 and 1,416 can reach mass one.

For each of these nine, greedily choose a base of independent row congruences in increasing order of n and then p. At every prime q, at most two base rows may have q|n. If two do, their projective directions must differ modulo q. These conditions imply the scalar map to the product of the row groups is onto: at a prime supporting two equations the two linear forms have unit determinant modulo q and can be solved modulo the larger q-power before reducing each component to its own period. A single primitive form is likewise onto. CRT combines different primes. Consequently the base congruence events are mutually independent, regardless of their intercepts.

For each other row select greedily the subset of base rows with which it forms another independent family. The part of that row's mass outside the full base union is at most its own mass times the product of the complementary probabilities for this subset. Add these bounds to the exact base union and round each term upwards in 64-bit fixed point. All nine strict cuts are below one. The largest is 18,226,981,269,771,932,630/2^64, for H=713. Every smaller step therefore has a missing exponent class for every choice of the fresh phases.

```bash
python3 stripe_720_power_centers_export.py /tmp/w74-7735.json
node fresh_ordinary_minimum_cell.mjs /tmp/w74-7735.json
```

The authenticated 17,696 earlier ordinary rows only define which suppliers are still available. Their already-fixed divisor events and the 148,593 earlier exterior events are outside this minimum theorem. Those events, additional primes, and algebraic exceptions can help a more general cover.
