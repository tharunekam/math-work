# Comparison for a positive fraction of long edges in the nearest-band exchange

Let \(D_{ij}=|i-j|\), let \(D'\) interchange labels 1 and 2, and let \(W_{n,L}(A)\) be the sum of the permanent weights of permutations having exactly \(L\) displacements of absolute size at least three. Then for all \(n\) and \(0\le L\le n/4000\),
\[
 W_{n,L}(D')\ge W_{n,L}(D).
\]
Equality in this range occurs exactly at \((n,L)=(0,0),(1,0),(4,0)\). The constant is uniform; the result permits arbitrary placements, lengths and matching patterns of the long edges. Sectors with more than \(n/4000\) long edges, which include the typical sectors of the full permanent, remain outside the argument.

## An upper bound for prescribed long edges

Fix \(L\) disjoint long row–column pairs, then omit their rows and block their columns. For the remaining row-by-row short matching, keep the mask on columns \(i-2,\ldots,i+1\) just before row \(i\). Initially negative columns are blocked, together with any prescribed targets in \(\{0,1\}\). At each row introduce column \(i+2\), blocking it if it is a prescribed target. A prescribed source row is skipped. Otherwise choose an unblocked offset \(j=0,1,3,4\) among the five columns. The weights are \(2,1,1,2\) in the natural case. Only transitions that leave the leftmost column covered survive, and then the mask shifts right one bit. Requiring terminal mask 3 excludes all uses of columns \(\ge n\).

Write \(T\) for the ordinary transition (no current skip or new blocked target), on all 16 masks in numerical order. Let
\[
 v=(1000,1637,1156,1799,1000,2159,1270,1091,
       1000,1468,1524,1000,1000,1091,1000,1000).
\]
Direct integer arithmetic gives \(6Tv\le17v\); the accompanying verifier lists all 16 slacks. The largest coordinate is less than three times the smallest. Every exceptional step has row sum at most 6 and therefore maps \(v\) to at most \(18v\). There are at most \(2L\) exceptional steps. At \(r=17/6\), therefore, the total short-completion weight for any prescribed pairs is at most
\[
       3 r^n (18/r)^{2L}\le 3r^n 49^L.
\]
There are at most \(\binom nL^2L!\le n^{2L}/L!\) possible sets of pairs, each having weight at most \(n^L\). Hence
\[
            W_{n,L}(D)\le3r^n(49n^3)^L/L!.
\]

## Lower bounds after the exchange

Let \(p_m\) be the swapped all-short permanent. Its first-return recurrence has weights \(4,8,9,8\) at lengths \(2,3,4,5\), as proved in the six-state short-sector note (daec2ea4e1c7b4ce29023508919ad37fb85c3e04). Put \(s=20/7\). These four truncated terms have sum larger than 1 at \(z=1/s\). Checking \(p_m\ge s^m/4\) for \(2\le m\le6\) and inducting proves this bound for all \(m\ge2\).

For \(L=1\), plant the cycle \(0\to3\to2\to1\to0\) of weight 24 and fill the remaining interval arbitrarily with short edges. Thus, for \(n\ge6\),
\[
 \frac{W_{n,1}(D')}{W_{n,1}(D)}
    \ge \frac{(120/119)^n}{12\cdot 140 n^3}.
\]
Here \(49s^4/24<140\). At \(n=4000\) this expression exceeds 1 and it increases thereafter since \((4001/4000)^3<120/119\).

For \(2\le L\le n/4000\), select three groups with sizes \(\ell_1,\ell_2,\ell_3\) differing by at most one, summing to \(L\). Take the first \(\ell_1\) sites, \(\ell_2\) consecutive sites starting at \(\lfloor n/2\rfloor\), and the last \(\ell_3\) sites. The two intervening intervals have at least two sites each; groups have mutual distance at least \(n/3\). Order all \(L\) labels by group. Cyclic shift by \(\lfloor L/2\rfloor\) sends each to a different group, since every group has size at most \(\lfloor L/2\rfloor\). Arbitrarily permuting the target labels within each group gives \(\prod_j\ell_j!\) distinct bijections satisfying the same restriction. Combining with independent short completions on the two intervening intervals gives
\[
 W_{n,L}(D')\ge (s^{n-L}/16)(n/3)^L\prod_j\ell_j!.
\]
Use \(k!\ge(k/e)^k\), the usual integral lower bound for \(\log(k!)\) with \(0!=1\), and convexity of \(x\log x\) to get \(\prod\ell_j!\ge (L/(3e))^L\). The preceding upper bound now gives
\[
 \frac{W_{n,L}(D')}{W_{n,L}(D)}
   \ge \frac{(120/119)^n}{48[12000(n/L)^2]^L},
\]
using \(9e^2\cdot49s<12000\).

For \(x=L/n\le1/4000\), \(x\log(12000/x^2)\) increases up to \(1/4000\) and is at most \(27/4000\), since \(12000\cdot4000^2<e^{27}\). Also \(\log(120/119)\ge1/120\). Here \(n\ge8000\), so \(n(1/120-27/4000)>\log48\). The ratio is strictly larger than 1. For \(L=0\) the cited six-state argument gives the asserted comparison with exactly its three exceptional equalities.
