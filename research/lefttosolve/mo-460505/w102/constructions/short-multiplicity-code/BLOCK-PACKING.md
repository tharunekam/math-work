# Pair packing among the short directions

In the regular elementary ternary 2,187-point model, the 109 vector hosts give 109 four-element blocks on the 112 short directions \(S\). Two blocks have at most one common point. A point \(s\) is in \(r_s=1+3w_s\) blocks and has exactly \(3r_s\) distinct neighbors. Here \(\sum w_s=108\). The following conclusions use only these packing data up to the threshold enumeration, where the [established flat and ternary conditions](WEIGHT-SQUARE.md) are also imposed.

* Every seven short points have total weight at most 41.
* At least 30 short points have positive weight.
* The second moment \(Q=\sum w_s^2\) is at most 432. At least 3,780 of the 5,886 unordered vector-host pairs are disjoint. The dual multiplicity code has at most \(432-108=324\) words of weight two.

The geometric model already has the stronger support bound 31 by the [earlier geometric support theorem](../support31/SUPPORT-31.md). Here the elementary support bound 30 and its [explicit sharp example](MINIMUM-SUPPORT.md) use only the abstract block packing. The squared-moment and seven-point bounds strengthen the earlier [sign-cube calculation](SHORT-BASIS.md) and [geometric moment exclusions](WEIGHT-SQUARE.md). They apply to every candidate in this model.

## Counting pairs in an arbitrary subset

Fix \(U\subseteq S\) of size \(t\) and weight \(W\). Its 109 block intersection sizes \(k_B\in\{0,1,2,3,4\}\) sum to \(I=t+3W\). The block pair packing gives \(\sum_B\binom{k_B}2\le\binom t2\). Among \(b\) groups of total size \(I=bq+u,\ 0\le u<b\), the smallest pair sum is
\[
 C(b,I)=b\binom q2+uq .
\]
Moving one incidence from a group of size at least two more than another group decreases the pair sum. In particular \(I\le109+\binom{t}{2}\), since \(\binom{k}{2}\ge k-1\) for every \(k\). At \(t=7\), this yields \(7+3W\le130\) and \(W\le41\).

Write \(T=\{s:w_s>0\}\), \(m=|T|\). For the full support \(I=m+324\). For \(m\le28\) the pair bound is impossible. Indeed \(\binom k2\ge3k-6\) for integer \(0\le k\le4\), giving \(\binom m2\ge3m+318\). The difference \(\binom m2-3m\) is at most 294 on \(0\le m\le28\).

At \(m=29\) this lower bound is 405, with only 406 available pairs. The surplus \(\binom{k}{2}-3k+6\) equals 6, 3, 1, 0 and 0 at \(k=0,\ldots,4\). Thus every block meets \(T\) at least three times, except for at most one two-point intersection. At most one pair of \(T\) is unused. Each \(s\in T\) has at least 27 and at most 28 distinct neighbors in \(T\). Its \(r_s\) blocks give between \(2r_s-1\) and \(3r_s\) of these neighbors. Hence \(9\le r_s\le14\). Since \(r_s=1+3w_s\), all positive weights are either three or four. The total 108 then forces 21 weights of four. These 21 points would have restricted block incidence \(21+3\cdot84=273\), giving \(C(109,273)=219>\binom{21}{2}=210\). This proves \(m\ge30\).

## Single-vertex stars and common neighbors

For a chosen pivot of weight \(w\), let \(r=1+3w\) and \(a=1\) if it belongs to \(U\), or zero otherwise. Let \(x\) be the total intersection size with \(U\) over its \(r\) incident blocks. Labeling the pivot occurrences and its distinct neighbors gives
\[
 \max(ar,I-4(109-r))\ \le x\le\min((3+a)r,ar+t-a,I).
\]
For at least one such integer \(x\),
\[
 C(r,x)+C(109-r,I-x)\le\binom t2 .
\]
For each distinct pivot weight and \(t=1,\ldots,111\), the finite check applies this test to the heaviest \(t\)-point set containing the pivot and the heaviest \(t\)-point set avoiding it.

There are \(z=112-m\) zero-weight vertices and each belongs to just one block. A pivot of weight \(w\) misses exactly \(111-3r=108-9w\) other vertices. On any \(t\)-set \(U\) we use the lower bound
\[
 Y=\sum_{s\in U}\max(0,z-108+9w_s)
\]
for its incidences of adjacency with zero-weight vertices. The contribution of a zero-weight pivot to this lower bound vanishes. If a zero-weight vertex has two given distinct neighbors in \(U\), they are all in its unique block. Each pair from \(U\) can occur with at most two such zero-weight vertices. Therefore \(C(z,Y)\le2\binom t2\).

One further inequality accounts for neighbors of every weight. The number of ordered incidences from vertices of \(U\) to neighbors, including the neighbors in \(U\), is \(3\sum_{s\in U}r_s\). At most \(2\binom t2\) terminate inside \(U\). For an outside vertex \(p\), count its neighbors in \(U\) first by giving one free place per incident block that meets \(U\). There are at most \(\min(t,r_p)\) such blocks. For a block containing \(k\ge1\) members of \(U\), the total extra places needed by its \(4-k\) outside points are \((4-k)(k-1)\le2\binom k2\). Each inside pair occurs in at most one block. Consequently
\[
 3\sum_{s\in U}r_s\ \le\ \sum_{p\notin U}\min(t,r_p)+4\binom t2 .
\]
The enumeration applies both numerical tests to every heaviest prefix.

## The largest remaining profile

Enumerate the descending threshold sizes \(n_j=|\{w\ge j\}|\) as in [the weight moment calculation](WEIGHT-SQUARE.md), using basis weight 41 and support size at least 30. The previous flat-cap sizes, flat-weight limits, positive-point extension bounds and weighted ternary isotropy tests continue to hold. The block, star and neighbor inequalities leave exactly one threshold profile with \(Q>432\). It has \(Q=434\) and weights
\[
 12,\quad 4^6,\quad 3^{20},\quad 2,\quad 1^{10}
\]
on 38 vertices. Here powers denote multiplicities.

Let \(p\) be the weight-12 vertex. It lies in 37 blocks, whose other vertices cover the 111 other points exactly once. Every zero-weight vertex lies in one of these blocks. The 72 blocks avoiding \(p\) are therefore four-sets on the other 37 positive vertices. A remaining vertex of weight \(w\) appears in exactly \(3w\) of the 72 blocks.

Call the six weight-four vertices heavy, and the ten weight-one vertices light. Each heavy vertex has twelve off-pivot blocks and consequently meets all 36 other positive vertices there. Each light vertex has three off-pivot blocks that must accommodate its six distinct heavy neighbors. By convexity these give at least three heavy-pair incidences per light. Each pair of heavy vertices can occur with at most two lights in their unique shared block. Thus the upper bound \(2\binom62=30\) equals the lower bound \(10\cdot3=30\). Every light sees two heavy neighbors in each of its three blocks, and all 15 heavy pairs have blocks completed by two lights.

Each heavy vertex has seven further blocks, each containing three of the 21 vertices of intermediate weight. This gives 42 different one-heavy blocks, while the remaining \(72-15-42=15\) contain only intermediate vertices. They require \(42\binom32+15\binom42=216\) distinct intermediate pairs, exceeding \(\binom{21}{2}=210\). This eliminates 434. The eight profiles remaining at 432 are recorded as unclassified, with no geometry asserted for them.

Finally, the exact number of intersecting unordered vector-host pairs is \((9Q+324)/2\). Hence it is at most 2,106, leaving at least 3,780 disjoint pairs. [Dependency-free Node checker](verify-block-packing.mjs) · [Complete extremal profile receipt](block-packing-receipt.json)
