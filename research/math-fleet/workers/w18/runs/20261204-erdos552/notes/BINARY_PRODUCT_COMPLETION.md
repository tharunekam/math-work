# Binary product: obstruction, bounded rewiring, and a small completion

Research for w18 / `Erdos552.erdos_552.parts.ii`. These are paper proofs
and one explicit finite certificate, not new Lean-verified declarations.
No search was run for this task; the positive example relabels an existing
q6 witness. Verified Lean modules are unchanged. The root remains unresolved.

## 1. Setup

Let B be any b-fold cover of K_b. Normalize the matching of a twofold
K_2 cover to preserve its label x in {0,1}. Product vertices are

```
(s,x,j,y),  s,x in {0,1},  j,y in a b-element set.
```

The 2b product fibers are indexed by (s,j), each with 2b labels (x,y).
Native tensor edges go between (s,j) and (1-s,l), j!=l. They preserve x
and use B's matching on y. Each vertex has d=b-1 native neighbors.

There are two formerly missing classes:

* Q: same-side fiber pairs (s,j),(s,l), j!=l; at most d neighbors.
* D: the opposite-side same-index pair (s,j),(1-s,j); at most one neighbor.

All fillers below can be arbitrary permutations mixing x and y. All
graphs are loopless, have no edges inside a product fiber, and have at
most one neighbor in each other product fiber. A full completion has
degree 2b-1 at every vertex.

## 2. The pair-count invariant

Fix a side s. Call a pair eligible if its two vertices have this side,
the same label x, and different indices j. There are

```
2*b^2*binom(b,2)
```

eligible pairs: choose x, two indices j, and the two y labels.

Each opposite-side native center has neighbors with a single common x,
in distinct j-fibers. If it retains n native edges, it contributes
binom(n,2) eligible pairs. Each same-side Q-center has r Q-neighbors,
split as r0+r1=r between the two x classes. It contributes
binom(r0,2)+binom(r1,2) eligible pairs. This is at least

```
f(r) = floor((r-1)^2/4),   r>=0,
```

with the minimum attained by splitting as evenly as possible. The formula
also gives f(0)=f(1)=f(2)=0.

In a C4-free graph, no eligible pair can be charged by two different
centers. Different edge classes at the same center charge different
endpoint sides. Consequently, summing over both sides gives the exact
necessary bound

```
sum_v [binom(n_v,2)+binom(r_v0,2)+binom(r_v1,2)]
    <= 4*b^2*binom(b,2).
```

Edges not included in these charges may create more common neighbors;
ignoring them only weakens the necessary condition. In particular the
D-fillers are unrestricted by the argument.

## 3. Full native retention: no completion for b>=7

If every native edge is kept and every missing matching filled, n=d and
r=d at all vertices. The fixed-side count gives

```
binom(b-1,2)+floor((b-2)^2/4) <= binom(b,2),
floor((b-2)^2/4) <= b-1.
```

This fails for every b>=8. At b=7 it is an equality. Equality forces all
six Q-neighbors of every vertex to split 3+3 between x=0 and x=1.
Therefore the graph of Q-edges induced on each fixed (s,x) block is
3-regular on b^2=49 vertices. This contradicts the handshaking lemma:
49*3 is odd.

**Theorem:** For every b>=7, the native tensor of a twofold K_2 cover
with ANY b-fold K_b cover cannot be completed to a C4-free (2b)-fold
K_(2b) cover while retaining all native edges. Both missing matching
classes may be filled completely arbitrarily.

The counting agent independently checked the inequality and the b7
parity argument. The proof imposes no reflection, group, or field model
on B or on the fillers.

## 4. Retaining all native edges with a degree deficit

Keep all d native edges but allow a partial completion of minimum degree
at least 2b-1-C. Since D contributes at most one neighbor, every vertex
has at least e=max(b-1-C,0) Q-neighbors. The pair count gives

```
f(e) <= b-1.
```

Equivalently, e<=ceil(2*sqrt(b)). Thus the minimum degree of ANY such
C4-free partial completion is at most

```
b + ceil(2*sqrt(b)).
```

In the deficit notation,

```
C >= b-1-ceil(2*sqrt(b)).
```

Keeping all native edges therefore costs b-O(sqrt(b)) degree compared
with a full doubled cover. The b7 full-completion parity obstruction is
slightly stronger than this general numerical bound at that small order.

## 5. Bounded native rewiring: two separate budgets

Now allow native matchings to be changed as well. Suppose at most L
ORIGINAL native edges are lost at each vertex. They may be replaced by
arbitrary edges in their original cross-side, different-j fiber pairs.
The fillers in both formerly missing classes remain arbitrary. Suppose
the final minimum degree is at least 2b-1-C.

Retained original native degree is at least n=max(b-1-L,0). Regardless
of rewiring, the cross-side different-j class has capacity b-1, and D
has capacity one. Thus Q-degree is at least r=max(b-1-C,0).
Counting only retained original native edges and Q-edges gives

```
binom(max(b-1-L,0),2)
  + floor((max(b-1-C,0)-1)^2/4)
    <= binom(b,2).
```

This is a precise tradeoff between native rewiring L and final deficit C.
For fixed L and C, its left side has leading term 3*b^2/4 while the right
side has leading term b^2/2. Hence bounded native rewiring cannot preserve
a bounded additive degree deficit as b tends to infinity.

For a FULL final cover (C=0), putting
T=binom(b,2)-floor((b-2)^2/4) yields

```
binom(max(b-1-L,0),2) <= T,
L >= b-1-(1+sqrt(1+8*T))/2.
```

In particular L >= (1-1/sqrt(2))*b-O(1). This permits arbitrary replacement
edges in the native fiber pairs, not merely deletion. A successful
doubling construction must alter an unbounded, in fact linear, number
of the original tensor incidences per vertex somewhere; O(1) changes
at each vertex cannot suffice.

## 6. Deletion plus diagonal filling: one total deficit budget

If native edges may only be deleted, with no new non-tensor edges added
in native fiber pairs, there is a stronger single-budget conclusion.
Write n_v for retained native degree and r_v for Q-degree. Both are at
most d=b-1. Minimum degree 2d+1-C gives

```
n_v+r_v >= 2d-C,
```

because D-degree is at most one.

For 0<=C<=floor(d/2), the minimum possible value of
binom(n_v,2)+f(r_v) is binom(d-C,2)+f(d). To see this, first decrease
n_v+r_v to 2d-C (the objective is nondecreasing in either argument),
then write n=d-C+h, r=d-h. Increasing h changes the objective by

```
d-C+h-floor((d-h-1)/2) > 0.
```

Thus the minimum is at h=0: all missing degree is assigned to native
edges. Applying the global pair-count invariant yields

```
binom(b-1-C,2)+floor((b-2)^2/4) <= binom(b,2).
```

This forces C >= (1-1/sqrt(2))*b-O(1). If C>floor((b-1)/2), the loss is
already linear, so the conclusion that constant loss is impossible
holds without a small-C assumption. This closes the a=2 gap in the
deletion-and-diagonal-filling analysis of PRODUCT_COVER_BARRIERS.md.

## 7. Explicit b=3 completion

The large-order obstruction cannot be extended to every b>=3. Here is
a full q=6 reflection cover containing a native a=2,b=3 product. Index
the first three fibers by (0,0),(0,1),(0,2), and the last three by
(1,0),(1,1),(1,2). Use labels z in Z/6 and reflection matching
z -> f_ij-z with the symmetric array

```
* 0 2 5 0 0
0 * 4 0 5 0
2 4 * 0 0 3
5 0 0 * 5 1
0 5 0 5 * 3
0 0 3 1 3 *
```

The cross-block off-diagonal entries are all zero. Under the Chinese
remainder identification Z/6 = Z/2 x Z/3, each such map is

```
(x,y) -> (x,-y).
```

These are exactly the native tensor matchings for the twofold K_2
identity matching and the b=3 cover with all matching maps y -> -y.
The latter is C4-free: a four-cycle in a graph cover must project to
four distinct fibers, while there are only three.

For completeness, these are the three opposite-edge sums modulo 6 on
every four-set of the six fibers. Each row has three distinct entries,
which certifies C4-freeness of the full reflection cover.

| Four-set | Opposite-edge sums |
|---|---|
| 0123 | 0,2,3 |
| 0124 | 0,1,4 |
| 0125 | 3,2,4 |
| 0134 | 5,4,0 |
| 0135 | 1,5,0 |
| 0145 | 3,0,5 |
| 0234 | 1,5,0 |
| 0235 | 3,2,0 |
| 0245 | 5,3,0 |
| 0345 | 2,1,5 |
| 1234 | 3,0,5 |
| 1235 | 5,3,0 |
| 1245 | 1,2,0 |
| 1345 | 3,0,5 |
| 2345 | 3,1,2 |

The independent actual-graph checker confirms 36 vertices, degree 5,
90 edges, maximum codegree 1, and 20 triangles. The saved receipt is
`binary_product_b3_certificate.json`; it includes the matrix, all 15
arithmetic certificates, the relabeling of the original q6 witness,
and the validator SHA256. No new search was performed.

## 8. Scope

The full-native theorem excludes b>=7. At b=2 the two native matchings use disjoint pairs of fibers; independently relabeling the fibers of the existing q=4 cover realizes both. The cases b=4,5,6 are unclassified here.
The b3 example proves existence for one particular B-cover, not a
completion theorem for every cover of order 3. The bounded-rewiring
theorem excludes changes bounded independently of b, but does not
exclude a genuinely global construction changing Theta(b) native
incidences per vertex or one with no tensor subgraph at all.
