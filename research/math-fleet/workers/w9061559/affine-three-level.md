# Translating the twenty-divisor Hall obstruction

Let F(n) be the least open-interval length that suffices for every nonnegative integer offset and divisors 1 through n. The twenty pairs (d,a) in `three-layer-400.json` have largest divisor 398. Their three sets of hits, in untranslated coordinates, are

| Level | Coordinates |
| --- | --- |
| 0 | 0, 2, 6, 8, 20, 24, 26 |
| 1 | 389, 390, 398, 399, 401, 402 |
| 2 | 770, 772, 776, 778, 794, 796 |

For every h≥0 satisfying gcd(d+h,e+h) divides a−b for each two distinct pairs (d,a),(e,b), one has

    F(398+h) ≥ 1489+4h.

Indeed, generalized CRT gives z satisfying z≡−a modulo d+h simultaneously. Increase z by a common period until all endpoints are nonnegative. The hits of a row are z+a+j(d+h). Its predecessor at j=−1 is at most z−346−h; its successor at j=3 is at least z+1142+3h. All three displayed hits are strictly between those endpoints. In the open interval thus obtained, level j is translated by jh, so there are at most 7+6+6=19 distinct choices for 20 divisors. Its length is 1488+4h and every shorter length with the same starting point fails as well.

All multiples of lcm(1,…,26) satisfy the compatibility condition. To see this, gcd(d+h,e+h)=gcd(d+h,e−d) and all nonzero differences have absolute value at most 26. At h=0 compatibility holds by the integer certificate. This proves an explicit infinite progression with lower bound 4n−103. In particular the original certificate works already for n=398 as well as n=400.

## Uniform explicit bound

One can use many more h. For each q=2,…,26, eliminate the residue h≡−d (mod q) whenever q divides d−e but does not divide a−b. These are precisely the incompatible shifts, since a failure is witnessed by q=gcd(d+h,e+h). Restrict to h=70t. The script `translation_sieve.py` constructs the periodic allowed list from the twenty pairs. Its independently reproduced period in t is 8,498,776, with 586,872 allowed residues and maximum circular gap 130. In particular for every integer n≥398 there exists an allowed h≤n−398 with n−398−h≤9,099. Since F is nondecreasing in the number of divisors by restricting the tuple, it follows that

    F(n) ≥ 4n−36,499     (n≥398).

The affine family has an elementary CRT proof. The stated numerical gap uses the supplied exhaustive integer sieve. The companion Lean certificate applies to the specified finite interval at n=400. The stronger published asymptotic lower bounds and the unresolved asymptotic upper bound concern different assertions.

Run `python3 translation_sieve.py` next to `three-layer-400.json` to reproduce the gap and validate the base row and neighborhood counts.
