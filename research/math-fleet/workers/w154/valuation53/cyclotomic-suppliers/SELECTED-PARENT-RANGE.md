# Independent finite replay by bounding every selected parent path

This replay concerns the uncharged repeated prime-power component at binary valuation a=2m with m odd. It uses the [seven forced ordinary primes](FIFTH-SUPPLIER.md), the [twin-terminal theorem](TWIN-MERSENNE.md), and the path inequalities underlying [the Cunningham-chain argument](CUNNINGHAM-CHAINS.md). Their local hypotheses are that the component contains ordinary primes only and no repeated odd prime divides its roots or their successor numerators. Put q≥11 prime, j≥2, k=j−1, s=q^k and X=4^s. The prerequisites imply q≡29 mod 30, k odd, and primality of
```
2s+1,  2s+3,  2X−1,  4X−3,  8X−1,  16X−3,  32X−7,  64X−15,  128X−31.
```
The integer S=42,133,553 is a chosen numerical threshold. This computation excludes every s<S and every q^(k+1)<S², without consulting a Mersenne catalogue. For k=1 the latter condition is exactly q<S. Since q^(k+1)|m, a counterexample to the charged-part inequality must have a≥2S² once such a part has been forced by the argument in the accompanying cross-family note. The present computation excludes the free part in those stated ranges; it does not by itself establish that a free part must exist in any given unitary perfect number.

## Prime bases

The [standalone Node.js program](verify_selected_parent_range.mjs) generates its own Eratosthenes sieve. There are exactly 319527 primes q≡29 mod30 below S. Requiring 2q+1 prime leaves 65813, and requiring 2q+3 prime leaves 12590. Direct trial division of the seven forced forms by odd primes ≤65535 eliminates all but 46.

For each remaining q the program bounds the maximal reciprocal contribution of **every** possible selected ordinary path. The least terminal is 2X−1. Other terminals have the form 2^d X−1 with d a positive odd integer and 2q+d prime. On a path write a current vertex as v=2^d X−b, where 0<b<2^d. Adding a parent of multiplier 2^l replaces (d,b) by (d+l,2^l b+1), preserving this inequality. All component primes are 1 mod3. A parent multiplier c obeys c≡2 mod3. If c<X, then it has no odd factor: any such factor would be an ordinary child ≤c<X, contrary to the least-prime bound. Thus c is a power of two with odd exponent. A multiplier with an odd factor is >X.

Fix an odd depth D∈{9,13}. Work in units 2^(−D)/(X−1) for sums of 1/(p+1). A known slot (d,b) costs at most 2^(D−d) units. A candidate parent slot with a proper divisor may be discarded. For all possible multipliers 2^l with d+l≤D enumerate the remaining branches and take their maximum. Any parent beyond depth D and its entire predecessor path cost at most one unit: the geometric path bound is <2/(parent−1), and parent−1≥2^(D+1)(X−1). This also covers a nonbinary multiplier >X≫2^(D+1). A path that stops is covered by the same upper allowance. The sum is taken over all possible terminals d≤D. Admitting terminal and ancestor choices independently can only increase the bound, since the selected actual paths are disjoint. The remaining d≥D+2 have total contribution at most 2/3 of a unit, by the geometric tail for distinct odd exponents. Multiplying the result by three makes every operation an integer comparison.

The normalized sum (X−1)Σ_p 1/(p+1) is strictly greater than (X−1)²/[X(X+1)]>1−3/X, by the exact component product. A strict dynamic-program bound below one has gap at least 1/(3·2^D). Since X≥4^29>9·2^D, that excludes the component. The trial divisors are always proper: every tested integer has magnitude at least X−1, while the divisors do not exceed 4000000. This calculation uses integer residues throughout. For Number arithmetic the modulus is ≤4000000, and each modular product is <2^53. All modular powers outside this bound use BigInt.

The two depths with trial factors ≤65535 eliminate 33 of the 46. Raising the trial bound to 4000000 eliminates 10 more. The three remaining prime bases have direct proper divisors:
```
q=882449:    84715249 | 2^(2q+3)−1;
q=1975049:   7900199 | 2^(2q+1)−1;
q=22766129:  25875671 | 32·4^q−7.
```
For q=22722839, which needed a separate conditional argument in the direct table, the independent path recursion already excludes it at D=13, with upper fraction 24488/24576. The q-specific terminal and ancestor options are retained only if they survive exact modular tests.

## Higher odd powers

For k≥3 and q^(k+1)<S² one has q<√S. Also every s=q^k<S has q^(k+1)≤s²<S². Enumerate all such prime q≡29 mod30 and all odd k≥3 using BigInt products. There are 8 with s<S and 107 with s≥S. Every case has a proper divisor ≤4493 of a forced quantity above. The first eight consist of cubic powers of 29,59,89,149,179,239,269 and the fifth power of 29. This completes both ranges.

The dynamic program is an independent exact-integer verification method for the same finite exclusion as the direct SHA-256 certificate cf0ddec0bf690596b15654571f003ff71f5b4eed8631608e81a179301dbb116f. To reproduce run `node verify_selected_parent_range.mjs`. It prints the entire count progression and dispositions and fails on any missing case. No primality claim is inferred from failure of a trial search. This is a private finite computation with an ordinary proof of correctness and no Lean kernel receipt.
