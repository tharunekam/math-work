# Complete bands at c=0 from two field orders

Suppose q≥4 is a power of two and q+1 is an odd prime power. With k=q−2,
every integer N from (k+1)² to (k+3)²−1 admits a simple k-regular graph
without four-cycles. This applies, in particular, at the even degrees
2, 6, 14, 254 and 65,534, coming respectively from q+1=5,9,17,257
and 65,537. The general supply of such neighboring field orders is a
separate arithmetic condition.

The binary lower construction already covers the lower endpoint because
(k+1)²=kq+1, and it continues through q². The upper binary construction
and even-factor descent cover q²+1 through q(q+1). We give a direct common
construction for the two remaining blocks, applicable at field orders
Q=q and Q=q+1. It also realizes the intervening binary block without
degree descent.

In a field of order Q choose t=q distinct old columns; t is even and
k=t−2. Label their cyclic positions 0,1,…,t−1 and use the affine
cross-matchings between positions at distance 1,…,k/2. These make a
k-regular graph on tQ points. We can add any 0≤r≤t centers. Pair the
first 2⌊r/2⌋ columns consecutively, remove k cross-matching edges
in each pair, and connect each removed endpoint to its own center.
If r is odd, position r−1 has the remaining center and position r is
an uncentered helper b. In characteristic two choose b nonzero, which
can be arranged for every r by placing zero at position 0.

The reflection z ↦ b²−z in the helper has (Q−1)/2 distinct two-element
orbits in odd characteristic and Q/2 in characteristic two. Pick k/2
of those orbits. Remove the cross edge from each of their k points to
the unmatched centered column. Give the deleted endpoints in that centered
column their center as new neighbor and insert the k/2 reflection edges
in the helper. Every old degree stays k and every new center has degree k.
The affine-host proof includes the internal reflection edges.

Thus the first rectangle covers [q²,q²+q] and the second covers
[q(q+1),q(q+1)+q]. The last order is q²+2q=(k+3)²−1 as required.

For q=4,8,16, `PYTHONDONTWRITEBYTECODE=1 python finite_zero_band.py`
independently checks every graph in the relevant band, including the
GF(9) case using a square root of −1 over GF(3). Two independent checks
confirm exact degree and exclusion of C4 in all 112 graphs. The explicit
generator and these finite receipts are distinct from the paper proof
at the larger parameters.

| k | First order | Last order | Orders checked |
|---:|---:|---:|---:|
| 2 | 9 | 24 | 16 |
| 6 | 49 | 80 | 32 |
| 14 | 225 | 288 | 64 |

Generator SHA-256: `f1e0063c0ee024dcb2dfc3b2dd6b2bf518093c2d2182a03ccca42fad38ef3318`.
Receipt SHA-256: `1e47a88a9f62f6b174bc9e952ef0f9e50aac0b82d898be6f175d884f50868a1b`.
