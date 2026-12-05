# Same-vertex codimension-five deficit bounds from four-dimensional singular sheets

Let X be an integral-acyclic n-dimensional original on m≥10 vertices with k=m−n=5. Write r=binom(m−1,n)−f for the old top-face deficit. Assume r≤34,
```
floor((m−5)r/5 − 2m) ≤ 20,
max_{0≤h≤r} [5h − 2 ceil(m(h+10)/(m−4))] ≤ 22.
```
Then X extends on exactly the original vertices. This general result permits missing faces in every lower dimension. In particular it covers 10-vertex dimension-five inputs through deficit 34.

W112's sharp missing-face estimate at 3927a0cd3672224f6e92f6b23d74265b7e626527 shows that five missing (n−2)-element sets would cost at least 15+10+6+3+1=35 units of deficit, so there are at most four. All smaller faces are present: each missing (n−3)-element set would have eight missing direct cofaces of size n−2. A missing (n−2)-set has seven available (n−1)-element cofaces. Every other missing set of the same size can block at most one. Restore these missing faces by elementary pairs of sizes n−2 and n−1. The result remains integral-acyclic with exactly f old top faces and the full (n−3)-skeleton.

Let s be its number of missing (n−1)-element sets, t its total n-element faces and T the n-element ridges occupied by the top family. Its full lower skeleton and H_(n−3)=0 imply that the (n−2)-cycle lattice among its present (n−1)-element faces has rank binom(m−1,n−1)−s. For instance, each missing (n−1)-face boundary fills using present faces, so projection of the full cycle space onto the s missing coordinates is surjective. Exactness one degree higher gives t=f+binom(m−1,n−1)−s. If the original active apex rank criterion already holds, there is a full completion. Otherwise (m−n)T≥m(f+10), so t≥T≥ceil(m(f+10)/5). Using binom(m−1,n−1)=(m−5)binom(m−1,n)/5 gives
```
s ≤ floor((m−5)r/5 − 2m) ≤20.
```
The s complementary six-sets have binary independent boundaries by transposing the full simplex incidence in these missing coordinates. The full simplex top boundaries span the preceding full cycle space, whose evaluations onto the s coordinates are surjective as above. Every nonempty subfamily of at most twenty independent six-sets has a free ridge, by ClosedUniformLayers.md. Restoring the complementary elementary pairs of sizes n−1 and n fills the (n−2)-skeleton. Let X' denote this integral-acyclic enlargement; no n-dimensional face was added.

The combinatorial dual A=(X')* has full two-skeleton and dimension at most four. Its five-vertex facets are the complements of absent n-element ridges of X'. Exactness after lower restoration gives exactly r such sets. If they are absent, A itself is an integral three-tree. Otherwise perform any sequence of free top/ridge collapses until the top carrier is globally closed, of size h≤r. An empty carrier is triangular on reversal. For a nonempty closed residual, if any true deletion/link active rank is at most nine, its full top boundary has a physical unit. Otherwise (m−4)T_A≥m(h+10), so its total singular tetrahedral excess is at most
```
5h−2ceil(m(h+10)/(m−4)) ≤22.
```
SINGULAR-EXCESS-TWENTY-TWO.md supplies a full physical unit also in this case. Restoring the free tetrahedral rows and their top columns preserves an actual full-column unit. The omitted-row criterion therefore provides an integral spanning three-tree of A, whose combinatorial dual is a same-vertex extension of X. This proof uses the general physical theorem at 1f639ac6695e9e086745093ad88087f2e81ecd14, the earlier relative rank/corank-nine theorem, and the all-degrees same-vertex transfer; no symmetry assumptions enter.

| m | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17–18 | 19–20 | 21–24 | 25–27 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Every deficit through | 34 | 29 | 26 | 24 | 23 | 22 | 21 | 20 | 19 | 18 | 17 |

The table is obtained by evaluating the two displayed integer inequalities at every h from zero through the candidate deficit. ClosedUniformLayers already covers every deficit ≤16 at k=5 for all m.