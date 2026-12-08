# Sharp nonaxis capacity for genuine primes in original A154258 square shells

When m and p are odd primes and δ=p−m² is nonaxis, each original h≤2m with both h and h−δ in the eligible Fibonacci-square shift set gives a registered input n=m²+h certified by p. The global theorem 26b94f5e8d757f2c4bd44d721e87233c3e5dbbf3 and full numerical proof 34bbf6cb9a99d2ada59da59c64ef233533d9f2c4 bound the number of distinct inputs by 14. This is attained by genuine primes in both orientations.

The earliest possible prime root is m=13,873 with p=192,458,969=m²−1,160. Exactly 14 distinct original offsets, the largest 27,501, meet the same prime. The earliest positive orientation is m=257,141, p=66,121,514,621=m²+20,740. Its largest original offset is 514,233. The accompanying table gives every original and alternative index for the two examples. All roots and residuals below are certified by integer division and an independent Lucas proof DAG.

For m≤10^6, negative |δ|<m²≤10^12 by positivity of p, and positive δ≤2m−2 because the alternative shift is at least two. All global maximizing even displacements through 10^12 were exhaustively identified in 079fe63b13db134f460205bf0e910b403a0fe63e. The eight magnitudes are 1160,20740,372104,6677060,119814920,2149991428,38580030728,692290561604. For each fix the complete, exact 14-offset fiber using the nonaxis height bound. For positive δ the largest upper offset must be ≤2m, and for negative δ the largest lower offset must be ≤2m. This rules out both signs of the last six magnitudes for the entire range. Positive 1160 and negative 20740 give multiples of three for every surviving prime root. The resulting exact classification through one million is

* 9,940 genuine pairs with p=m²−1,160;
* 8,400 genuine pairs with p=m²+20,740;
* 18,340 distinct prime pairs, at 17,298 distinct prime roots, including 1,042 roots with both optimal primes.

The two respective sets of original offsets are disjoint, so the exact number of distinct original integers witnessed by such an optimal nonaxis prime in this range is 256,760. Distinct m have disjoint prime-square shells. These are every genuine shell input certified by a nonaxis prime at the universal maximum load, not a claim that all other shell inputs are prime-free.

Completeness uses an Eratosthenes list of all possible integer prime roots and successful exact proper divisions for every discarded residual in the four surviving sign intervals. The independent full-order Lucas replay checks all 35,638 distinct positive primes (including original roots), with 61,298 recursive nodes and 227,703 factor edges. It checks the exact factorization of each p−1, the full power equality and one coprimality for every factor.
