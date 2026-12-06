# The exact complement and eight-deletion neighborhood of the symmetric 40-point set

Let $W$ be the reflection-invariant 40-point selection in $[1,90]$ found in the December 6 reflection-pair classification. For every four-term-arithmetic-progression-free set $S\subseteq[1,90]$ with $|S|=41$,
$$8\le |S\cap W|\le31.$$
The earlier overlap results applied to the 2,394 selections in the original catalogue. This calculation establishes both bounds for the additional symmetric selection itself.

$$W=\{1,2,3,5,6,9,10,15,16,19,22,24,26,27,29,30,35,37,41,45,46,50,54,56,61,62,64,65,67,69,72,75,76,81,82,85,86,88,89,90\}.$$

## Exact complement capacity

The 50-point complement contains 143 four-term progressions. To select 34 points free of progressions one must delete at most 16 points meeting every one of those 143 edges. The binary search picks a vertex of maximum current incidence. Its first branch deletes that vertex and charges it to the budget. The second branch keeps it and removes it from the remaining edge constraints. A collection of disjoint unhit edges is a lower bound on the remaining budget. The exhaustive binary search closes after 21,961 calls. A separate branch on vertices of a shortest remaining edge also rejects 34, after 10,389 calls. The following 33-point subset of the complement avoids all 1,305 progressions in the interval.

$$\{4,7,8,12,14,18,21,23,31,32,34,39,40,42,43,48,49,51,52,53,57,59,60,68,70,71,73,77,79,80,83,84,87\}.$$

Thus the capacity is 33 and a 41-point set must use at least eight points of $W$.

## Eight deletions

If $|S\cap W|=40-d$ with $0\le d\le8$, then $S$ adds $d+1$ outside points. The verifier visits each of the 100,146,724 deletion masks once. An outside point becomes eligible when every three-point subset of the retained witness which would complete a forbidden progression with it has been broken. There are 294 such progressions. On masks with enough eligible points the verifier tries every admissible addition in increasing order. When inserting a point it tests every physical progression through it having two or more outside members.

| Deletions | Removal masks | Masks with enough eligible outside points |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 40 | 0 |
| 2 | 780 | 0 |
| 3 | 9,880 | 0 |
| 4 | 91,390 | 0 |
| 5 | 658,008 | 0 |
| 6 | 3,838,380 | 4 |
| 7 | 18,643,560 | 130 |
| 8 | 76,904,685 | 2,312 |

The insertion search required 6,948 calls across 2,446 masks and returned zero 41-point selections. Together these checks extend the original catalogue's overlap conditions to the symmetric witness. The global interval bound of 40 still requires the remaining intersection sizes.

The [replay](verify-symmetric-overlap.mjs) checks the two witnesses, the complement upper bound and the complete neighborhood against the [receipt](symmetric-overlap.json).
