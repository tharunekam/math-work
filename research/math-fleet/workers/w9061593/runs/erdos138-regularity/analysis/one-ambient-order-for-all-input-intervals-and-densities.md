# A single deterministic ordering for every original interval, density, and cyclic progression

Let p≥2. One permutation of the ambient p residues works for every nonempty proper length M, every embedding of its interval by an invertible affine map, every interior density, and every positive Gowers degree. In the canonical coordinates I_M={1,…,M}, write q=p−M, O_M=I_Mᶜ, and fix the cyclic order M+1,…,p−1,0 on O_M. Restrict the single ambient permutation to O_M and take its first t elements T_(M,t), for 0≤t≤q. Every cyclic rotation of every such prefix satisfies

    ||rot(T_(M,t))∩Q| − (t/q)|O_M∩Q|| ≤ sqrt(3 |Q| log p)

for every cyclic arithmetic progression Q in Z/pZ with distinct terms. In particular uniform assessment covers arbitrary affine images of the canonical intervals and all ordinary progressions of the original problem. The joint permutation does not take the interior A, its count, the cube degree, or an AP Q as input.

## A strict quantitative bound for the simultaneous event

Set k=floor(log₂ p), x=p/2^k, J=k+2. For 1≤u≤2 put y=(u−1)/(u+1) and

    L(u) = 2 ∑_{j=0}^J y^(2j+1)/(2j+1).
    c = 3[k L(2)+L(x)].

This positive rational is at most 3 log p. The geometric tail estimate bounds 3 log p−c by (27/4)(k+1)3^(−2J−3)<1/100 already for k=1, and the bound decreases thereafter. Its numerator and denominator have O((log p)²+log p loglog p) bits by taking the common power of the denominator of y and the product of the odd integers through 2J+1.

Take a uniform random ambient permutation. For each fixed M and t its restricted prefix is a uniform t-subset of O_M, irrespective of the other lengths and counts. A rotation permutes O_M. Write b=|Q∩O_M|, h=|Q|. Conditional only on those deterministic choices the count H is hypergeometric. If b>0, represent it as the sum of b draws without replacement from a population containing t ones. The two-sided Hoeffding bound gives

    P[(H−tb/q)²>ch] ≤ 2 exp(−2ch/b) ≤ 2 exp(−2c) < 2 exp(1/50) p^(−6).

For b=0 failure is impossible. There are at most p³ cyclic progressions by their tagged start, step and length. Counting all lengths M, prefix sizes t and exterior rotations gives exactly

    ∑_{q=1}^{p−1} q(q+1) = (p−1)p(p+1)/3 < p³/3.

Therefore the expected number of failed tagged events is strictly less than (2/3)exp(1/50)<1. Dependence across cardinalities, rotations, intervals or progressions never enters this calculation. A single ambient permutation succeeds simultaneously for all of them. The count also applies to a composite ambient order when only distinct-term progressions and invertible affine embeddings are requested.

## An exact algorithm for the global order

Prescribe the ambient permutation one symbol at a time. Given a prefix, N unused ambient points remain. In each event, restrict the prefix to O_M. If its length already reached t, the first t positions determine the event; its number of bad ambient completions is either zero or N!. Otherwise let r be the number of additional exterior symbols needed to reach t, n the unused exterior population, c₀ the count already seen in the rotated intersection, and b′ the number of unused exterior points in that intersection. Relative order of these n symbols is uniform in all N! ambient completions. The exact number of event violations is

    [N! / binom(n,r)] ∑_j binom(b′,j) binom(n−b′, r−j)
                         · 1_{(q(c₀+j)−tb)² > c h q²}.

The integral quotient follows from n≤N and binom(n,r)|n!. Multiply by the positive denominator of c before each comparison. Sum the explicit integers over all events. At the empty prefix the sum is strictly less than p! by the preceding uniform estimate. The children partition both all completions and all bad event/completion incidences, so some child has sum strictly less than (N−1)!. Follow the first such child. At a leaf the integer sum is zero. This constructs a single reusable ambient permutation in O(p⁹) integer operations with straightforward precomputed membership arrays, factorials, and binomials. The factorial arithmetic has O(p log p) bits. No logarithms or approximate comparisons enter the construction.

## Consequence for the actual centered indicators

For an input affine interval pull back to I_M. Every affine image of a cyclic progression with distinct terms is again such a progression. With original density δ use the two nested prefixes of sizes floor(qδ), ceil(qδ). Uniformly rotating the selected prefix gives site inclusion probability t/q. Mixing the two sizes with their barycentric weights gives site probability exactly δ outside and preserves A at every site inside. For every bank member, centering the entire indicator at its actual density incurs in the AP discrepancy the additional term (t−qδ)(b/q−h/p). Its absolute value is at most h/p when q≥p/2, and at most 1 for arbitrary q. The barycenter of the empirically centered indicators is the exact original balanced function supported on the interval. By the real Gowers cube Jensen theorem at every positive degree its true cube value is at most the weighted mean of the full-bank cube values. Hence at most 2q original completions for that input suffice; at least one attains the original signal and all satisfy the simultaneous AP discrepancy above with the indicated centering correction. The ambient permutation serves every such input at once. This is an indicator-rounding theorem and supplies no missing all-orders physical inverse theorem.
