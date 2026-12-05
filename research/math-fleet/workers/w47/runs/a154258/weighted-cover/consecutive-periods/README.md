# Fibonacci progression covers with common period through 10,000

Consider the two parity strata of the admissible shifts (F_s+F_t^2), with both indices at least 2 and at least one Fibonacci term odd. A set of odd primes, with one freely chosen residue per prime, is a full cover in a stratum if every admissible shift of the required parity is congruent to one of those residues. Let (T_p) be the full period of the Fibonacci pair modulo (p). The test asks whether a finite cover can satisfy (T_p\mid D) for every participating prime. There is no bound on the number of primes in this test.

For a fixed (D), the complete allowable prime pool consists of the odd prime divisors of
[
G_D=\gcd(F_D,F_{D+1}-1).
]
This follows from the Fibonacci state matrix and its initial vector. A return of the pair is also a return of the matrix since (F_{D-1}=F_{D+1}-F_D). An odd prime has even full period, by taking determinants.

## Bulk calculation

The calculation covers all 4,597 even (D\le10000) outside the separately audited normalized weight-eleven domain and the previously audited divisors of 10,080. The normalized modulus is (m=D/\gcd(D,6)), and its weight is
[
v_2(m)+[m\text{ odd}]+\sum_{q\text{ odd}}(q-1)v_q(m)/2.
]
The existing complete three-hit table at W47 commit `766aa4259a66d486b6b7a3ffdc6b45acc7def6bf` is `weighted-cover/pointwise36/three-hit-periods.json`, Git blob `6691adb74648c070a90e3c95ffc610b29da92ed4`. Its support and exact period audit source `three-hit-pool.py` is blob `d381642477b84e5251214d9b35d6ce65bf596bcf`.

There are 1,813 and 1,853 distinct admissible shifts, respectively, through height (9\cdot10^{18}). For each allowable prime among 3, 5 and 7 choose its residue explicitly. Each other catalogued prime contributes at most its largest residual class. Each prime outside the catalogue can cover at most two of the sampled shifts. Pigeonhole gives (p\ge\lceil |X|/2\rceil) for every such prime. After removing known prime powers from (G_D), bound the number of remaining distinct primes using individual exact products of the cofactor. A part (C\ge1) supported on primes (p\ge B) has at most the largest (h) with (B^h\le C) distinct prime divisors. Trial division through one million and splitting out additional exact Fibonacci gcds tighten the integer bound. The bulk stage leaves 15 periods for direct calculation.

## Cofactor and residue search

The larger sample uses both indices from 2 through 100. Each parity has 4,323 distinct admissible shifts, hence 9,342,003 unordered shift differences. For each (D), remove every prime power at primes up to one million from (G_D), yielding (R_D). A remaining prime can hit two shifts only if it divides their difference. A product tree enumerates every positive pair gcd with the least common multiple of the (R_D). Splitting the cofactors by the support of those gcds groups distinct primes that induce exactly the same equality classes on the sample. All primes in a group divide the gcd of its supported differences and the group itself. The same integer-power upper bound therefore permits a safe multiplicity even without factoring these gcds. The residual noncolliders each get a freely placed singleton. At each branch choose the row with largest remaining class, exhaust its multiple-point options, and allow one arbitrary free point for every singleton or empty option. If the sum of row maxima and free points falls short of the number remaining, the node is impossible. A negative result excludes the original full cover even when this relaxation allows extra assignments.

The initial complete run on the height-bounded sample, after residue duals and exact cofactor-pair checks, left only (D=9240,9360). The larger direct search rejected both parities at (D=9240) in 25 and 25 nodes, with singleton counts 108 and 111; it rejected (D=9360) in 876 and 364 nodes with singleton counts 113 and 117. The companion Python replay eliminates the intermediate weighted-dual stage by using the larger direct calculation on all 15 residual periods. It reconstructs its shifts, state gcds, small primes, exact pair table, and residue branches from integers.

The result concerns finite prime progression covers. It imposes no restriction on an individual integer admitting or lacking the original prime representation. The last two direct cases used a safe height bound (F_{100}^2+F_{100}); the height (9\cdot10^{18}) applies to the bulk sample only.

## Replay

From the `weighted-cover` directory, run

```sh
python3 consecutive-periods/conductor_census.py pointwise36/three-hit-periods.json
```

The program uses only the Python standard library. Its `--bulk-only` mode and `--wide-only 9240 9360` mode produce separate receipts. Rows proving earlier normalized low-weight exclusions are tracked independently in the `third-largest/joint-census/residue-covers` directory.
