# A 31-digit exponent window for the 9239 sieve

Session sess-20261210-0100-a62e. This is a mathematical argument with two integer implementations. Its input is the finite uniform count for the original 91c7b2 order sieve. The [49-digit projection](../../../verification/pointwise-representability/session-a62e/short-windows/README.md) is checked in Lean. The recursive calculation here is separate from that verification.

## Result

Write P and R for the original [period and survivor lower bound](../../../lemmas/SunPeelingCertificateA639.lean). For each of the 575 rows (p,m), fix a forbidden class f(p) modulo m. Assume that at least R distinct integers in [0,P) avoid all the forbidden classes. Then at least

    D = 14599696691142550

distinct integers in [0,W) avoid them, where

    W = 5502474092115000000000000000000.

This holds for each assignment. Thus a uniform full-period count gives the same short-window count for every shift, by translating the forbidden classes before applying the result. The window is more than 10^611 times shorter than P. The input threshold for the square problem is still enormous.

[Two integer checks and bounds](../../../verification/pointwise-representability/session-a62e/short-windows/recursive/) · [Exact totals](../../../verification/pointwise-representability/session-a62e/short-windows/recursive/totals.json)

## 1. Select different residues

Use

    N = 137561852302875 = 3^6 · 5^3 · 7² · 11 · 13 · 17 · 19 · 23 · 29
    L = 40000000000000000
    W = NL.

The integer N divides P. Partition [0,P) into P/N consecutive blocks of size N. One block contains at least ceil(R/(P/N)) = 5050 different survivors. Their residues modulo N are distinct. Fix one of these residues x in [0,N) and consider the L integers x + tN with 0 ≤ t < L.

Each row whose modulus divides N is safe on this entire progression. For another row set g = gcd(m,N) and choose the largest prime divisor q of m/g. If s and t both hit the forbidden class, then m divides (s−t)N. Cancel g and use coprimality of m/g and N/g. This shows q divides s−t. It is immaterial whether q also divides N.

Thus deleting at most one residue of t modulo q suffices to prevent that row from failing. The table has 123 fully retained rows. Group the other 452 rows by q, writing k for the number of rows in each group. There are 222 groups, all with k < q. The actual forbidden classes can overlap or be absent. Enlarge their union within each group to exactly k classes. For example, the first groups (q,k) are (7,1), (11,5), (13,2), (31,11). All further upper and lower estimates apply to this padded sieve. Its survivors are safe for the original problem.

## 2. Bound the number left on any interval

Process groups in increasing order of q. For every interval of n consecutive integers and every choice of the prescribed numbers of deleted classes in the processed groups, write l(n), u(n) for valid lower and upper bounds. Initially both equal n.

For a new group with prime q, write n = qd+r with 0 ≤ r < q. There are r progressions of length d+1 and q−r of length d. On each progression, reindexing by the step q permutes residues modulo every earlier prime. Each earlier group still deletes exactly the same number of classes. Its locations may change, and the estimates are uniform in those locations.

Suppose a,A are bounds at d and b,B at d+1, with a ≤ b and A ≤ B. Among any h progressions the number of longer ones lies between max(0,h+r−q) and min(h,r). Valid lower and upper bounds on the total earlier survivors in those progressions are therefore

    low(h)  = h·a + max(0,h+r−q)·(b−a)
    high(h) = h·A + min(h,r)·(B−A).

Use the previous total minus the deleted classes, and separately the direct sum over the retained classes. Both estimates hold simultaneously, giving

    l_new(n) = max(l(n) − high(k), low(q−k))
    u_new(n) = min(u(n) − low(k), high(q−k)).

This accounts for prior exclusions inside each new class. In particular, it can improve on the single sum of upper bounds for hits. No statistical independence is needed.

## 3. Certify all queries on a finite grid

Start the grid with 0 and 1. From z append min(L, z + max(1, floor(z/4096))) until reaching L. This gives 128987 entries. Every step uses the old arrays until both new arrays have been computed.

For any n on the grid, take the consecutive grid entries y,z with y ≤ d < z. Both d and d+1 belong to [y,z]. For x in this interval use

    lower(x) = max(l(y), l(z) − (z−x))
    upper(x) = min(u(z), u(y) + (x−y)).

Indeed any length-x interval has an initial segment of length y and extends to length z. Adding one integer can increase its count by at most one. The bounds at the two endpoints hold for every assignment. These interpolated functions are nondecreasing on the chosen bracket, so using that same bracket for d and d+1 justifies the inequalities in step 2. No assumption that the stored arrays are monotone is required.

At the last group (4481,1), the interval of length L has bounds

    2891029047751 ≤ padded survivor count ≤ 597451223923378.

The upper bound concerns only the padded classes. The lower bound transfers to the original classes. The 5050 choices of x give disjoint sets of indices, so the total lower bound is 5050 · 2891029047751 = 14599696691142550. Each such index is strictly below W.

## 4. Fixed-input consequence

Take 4 ∤ n, t ≥ 1 and n > 8·9^E with E = (W+1)t. For each coefficient choice and each column, [the prime-order argument](../../../lemmas/SunPrimeOrderApplication062e.lean) gives a forbidden assignment for every shifted window. Use the count above for that assignment. It gives the row supply needed by the [wide-column geometry](../../../lemmas/SunWideColumnsA62e.lean). The same conclusion also follows from the abstract [finite-set application](../../../lemmas/SunShiftedSupplyA639.lean) after identifying the two order tables.

Write J = 16 floor(E/211), K = max(tD−max(676−t,0),0), and C = 2 if n ≡ 1 modulo 3, otherwise 9. There are at least CJK distinct positive residuals with a common pair of coefficients and

    n = r + 4^a · 9^b + 4^c · 25^d,
    a,c ∈ {0,1},    t+1 ≤ b ≤ E,    0 ≤ d < 9J.

For each r we have r ≡ 1 modulo 4, the 3-adic valuation is 0 or 2, and no prime p ≡ 3 modulo 4 with 7 ≤ p ≤ 9239 divides r. At t = 1 the count is at least 1.21834 · 10^46 when C = 2 and 5.48254 · 10^46 when C = 9.

These are candidates. The [sharp individual boundary](../../../lemmas/SunSharpResidualA639.lean) shows that failure still allows two different odd-valuation inert primes p ≥ 9283 and q ≥ 9311 with p < q for each residual. Many residuals could share such primes. A proof of Sun's conjecture needs a global two-square witness for every required input, including smaller inputs. This argument leaves that problem open.
