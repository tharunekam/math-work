# Erickson avoidance from 3,531 through 14,302

For every integer \(3,531\le m\le14,302\) and every integer \(c>m\), there is an edge-coloring of the countably infinite complete graph using exactly \(c\) colors such that every infinite induced clique uses a number of colors different from \(m\).

The [earlier explicit targets](../../paired/affine-grid/all-c-targets-2656.json), [triangular intervals](https://github.com/tharunekam/math-work/blob/3f4068261bfb5e9b9abb2d51e18c69667052e52e/research/math-fleet/workers/w842/support/balanced-low-targets/TRIANGULAR-INTERVALS.md), [triangular offsets](https://github.com/tharunekam/math-work/blob/184bd474789f2e2324986b9ddc9447e84364d11e/research/math-fleet/workers/w842/support/balanced-low-targets/FOUR-SIX-BOUQUET.md) and [intermediate order table](https://github.com/tharunekam/math-work/blob/36bc23d456b363a5574af6e1fbdb9d35634cf5fc/research/math-fleet/workers/w842/support/middle-order-intervals-20261208/README.md) cover 9,857 targets. For the remaining 915 the [near-ratio and residue results](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json) and [far-ratio theorem](https://github.com/tharunekam/math-work/blob/b53a3983bf8eca883b5639507a13f400762225f9/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-slots-512.md) reduce the obligation to \(25m<c<512m\) and \(c\equiv m\bmod3\). These sources credit Stacey and Weidl, Ranđelović and the previous W842 contributors.

## Intervals supplied by the four-role sample

Write \(T(n)=n(n-1)/2\). We apply the [balanced support construction and attachment shifts](https://github.com/tharunekam/math-work/blob/e082aa179a91b8fc7fcdda28f46e34664ea80f3f/research/math-fleet/workers/w842/support/balanced-low-targets/BANDS.md). For a shift \(1\le h\le5\), put \(x=m-h\). Choose \(S,r\) with
\[
 T(S-2)<x<T(S),\qquad
 T(S-1)<x\ \text{or}\ T(S-1)-x\ \text{odd},\qquad
 T(S)-2(r-1)>x.
\]
Every \(m-i\) for \(2\le i<h\) must be nontriangular. At order \(n\), let \(q=\lfloor n/4\rfloor\). If \(B\) support positions survive with disjoint recolored edges and no \(r\) positions enclosed by any \(S\) anchors, retaining \(e=0,\ldots,B\) positions gives every total \(T(n)+h-2e\).

Indeed \(j\) selected anchors have internal palette \(T(j)-2d\), where \(d\) is the number of complete retained supports. At most \(S-2\) anchors give too few colors, \(S-1\) misses by size or parity, and every \(S\)-set has more than \(x\) colors. The internal bound persists on larger selections. For \(h\ge2\), map the four roles onto \(h-1\) attachment colors and use another fresh color inside the infinite tail. If an attachment color is missing then a whole role is absent, every support is incomplete, and the internal palette is triangular. For \(h=1\), use the single tail color on every edge incident to the tail.

Each role independently permutes \(f\) slots per label among \(M=fq\) positions, for \(1\le f\le8\). The agreement probability for a pair of positions in one role is \(p=(f-1)/(M-1)\), and the expected conflict count is \(\binom M2(2p-p^2)^2\). Write \(S=4a+b\) with \(0\le b<4\). The usual enclosing-set bound on the expected number of dense \(r\)-sets is
\[
 \binom{4q}S \binom{fa}{r}^{4-b}\binom{f(a+1)}r^b\big/\binom Mr^3.
\]
Here the product of four binomial coefficients at fixed total number of enclosing labels is maximized by a balanced split, by log-concavity.

The alternative bound counts occupied labels. Let \(A_u\) be the number of \(r\)-slot subsets that hit all of \(u\) specified labels and no others. Partitioning all samples from these \(u\) labels by their actual occupied set gives
\[
 A_u=\binom{fu}{r}-\sum_{j<u}\binom uj A_j .
\]
For any weight \(y=2^{-b'}\in(0,1]\), set \(H=\sum_u\binom qu A_u 2^{b'(r-u)}\). Independence across the four roles bounds the expected dense count by
\[
 H^4\big/\big[2^{b'(4r-S)}\binom Mr^3\big].
\]
Indeed \(2^{-b'r}H\) is the weighted count for a single role and a dense tuple has weight at least \(y^S\). The verifier uses the weighted formula for \(4r\ge S\). With \(f=1\), every \(r\)-set of positions uses exactly \(4r\) labels and there are no conflicts.

Subtracting the floor of the sum of the two expectations from \(M\) bounds the surviving capacity from below in some sample. Deleting one still-present position from each bad pair or dense set proves the bound. Logarithms only select candidate estimates and weights. Every accepted bound uses the rational integer comparison, or the direct \(f=1\) argument. [Capacity verifier](capacity.mjs)

## Twin groups and the remaining pairs

Choose \(k\) with \(T(k-1)\le m<T(k)\), put \(D=T(k)-m\) and \(s=\lfloor(k-2)/(D+1)\rfloor\). When \(s\ge1\), the [twin-path construction](../twin-path-intervals-20261208/README.md) also supplies each interval
\[
 T(L)+1\ \le c\le\ T(L)+1+L-\lceil L/s\rceil .
\]
It uses \(L\) groups of twin vertices and paths of order at most \(s\) on the groups. A selection meeting \(j\) groups has between \(T(j)+1\) and \(T(j)+1+j-\lceil j/s\rceil\) colors. At \(j=k-1\) the upper bound is strictly less than \(m\) because \(s(D+1)\le k-2\); at \(j\ge k\) the lower bound exceeds \(m\).

The program checks the Git blob identity of the 2,656-target roster and uses the 29 relevant thresholds from the immutable order table cited above. The [range verifier](verify.mjs) forms the union of the available intervals separately for each parity and enumerates all remaining totals in the required residue class modulo three. For 671 of the 915 targets the union already covers every required total. For the other 244 it leaves 253,144 pairs. The [finite exception table](finite-gaps.csv) lists them in 14,861 progressions. Each line gives a target and inclusive first and last totals differing by multiples of six.

The verifier reconstructs the table byte for byte. It then finds 253,143 constant-role colorings and one ordered-role coloring using the [established affine and random-palette routines](../../paired/large-target-sieve/affine-strip/twenty-five.mjs). For each pair it rechecks the full palette, divisor exclusion and either the prime affine-plane parameters, the exact random-color binomial bound, or the single internal color. Each ordered-role witness also checks the affine progression for every possible first-class size. From this directory, the following command runs the endpoint and coloring checks.


```sh
node verify.mjs
```
