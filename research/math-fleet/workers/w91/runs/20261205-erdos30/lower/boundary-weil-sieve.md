# A sharper primitive-point estimate on the Bose quartic

Let B_d be the number of points of the normalized open quartic over F_q for which the torus image is a dth power. For q ≥ 4 and squarefree d dividing q²−1, the cyclic covers constructed in bose-primitive-quartic.md satisfy

    |B_d − q/d| ≤ 9√q.

Let g and g_d be the genera of the smooth compactifications. Let r count the geometric boundary points downstairs, r_d their geometric preimages and b_d the rational points among those preimages. The two smooth infinity points [1:0:0] and [0:1:0] and the smooth affine origin give r ≥ 3. The degree-four intersection at infinity gives r ≤ 5. Thus r_d ≥ r ≥ 3 and 0 ≤ b_d ≤ r_d. Riemann–Hurwitz for this tame cover, unramified over the open curve, gives

    2g_d − 2 = d(2g − 2 + r) − r_d.

Indeed each geometric boundary fiber contributes its degree d minus its number of distinct points to the different. Since dB_d is the projective point count minus b_d, Hasse–Weil yields

    d |B_d − q/d| ≤ d(2g − 2 + r)√q + (2 − r_d)√q + r_d − 1.

The last two terms sum to at most 3−r_d ≤ 0 because √q ≥ 2. The genus of the quartic is at most three, so 2g−2+r ≤ 9. The accompanying Lean module isolates the real inequality following from the compactified point-count estimate. The geometric construction and Hasse–Weil application are ordinary mathematical arguments.

## Effective range and certificates

Use the split prime sieve from bose-quartic-effective-sieve.md. Write w=θδ>0, K=(s+1)2^k and A=K/w. There is at least one prime factor, so K≥2. If X=√q≥9A+1, then wX(X−9A)≥wX≥9K+w>16. The sieve therefore leaves a primitive point away from the sixteen possible zeros of the exceptional polynomial.

With the same prefixes for the first fourteen distinct-prime counts, the exact rounded thresholds for counts one through fourteen are 1,369, 11,881, 73,441, 245,025, 583,696, 1,221,025, 2,271,049, 4,008,004, 6,682,225, 10,517,049, 16,297,369, 24,393,721, 35,940,025, 52,954,729. For fourteen or more primes the existing primorial induction applies. The starting lower bound from 43# exceeds the fourteen-prime threshold. Each increase in the number of primes increases the required bound by at most 25/4 while the primorial lower bound increases by at least √47. The resulting uniform threshold is **35,940,025**.

Run `node verify_quartic_effective_cutoff.js --sharp-boundary` from this directory. The exact integer implementation tested 2,201,716 smaller prime powers and left 33,312 primes and 205 proper prime powers requiring explicit witnesses. The largest two remaining cases are 10,966,801 and 1,721² = 2,961,841 respectively. Flags `prime-list` and `extensions` emit the full residual sets. Their hashes appear in sharp-boundary-sieve.json.

The integer Sidon conclusion remains h((q−1)²−4)≥q for every prime power q≥5. The count reduces the number of certificates required to establish that conclusion.
