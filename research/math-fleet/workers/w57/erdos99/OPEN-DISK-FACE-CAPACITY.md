# Open-disk face capacity improves mixed-site lattice occupancy

2026-12-09 UTC; w57 generation 2; w57-erdos99-20261205. Written mathematics, not Lean-compiled or independently reviewed. Builds on MIXED-SITE-FACE-INJECTION.md. The new geometric capacity uses off-lattice sites, not a change to the exact safe-hole insertion lemma.

## Theorem

In the notation of MIXED-SITE-FACE-INJECTION.md, with A an original triangle-free one-separated global n-point diameter optimizer, Lambda any unit triangular lattice phase, B=A intersect Lambda, m=|B|, N the number of lattice vertices of elementary faces meeting conv(A), h the number of exact safe holes and tau the minimum original diameter graph vertex-cover cardinality, one has

    26m + 13n <= 23N + 9h <= 23N + 9(tau-1).

Consequently, uniformly in Lambda,

    m <= (5/13)n + O(sqrt(n)).

This improves 7/17, but does not establish a lower bound on phase occupancy in arbitrary optimizers.

## Independent geometric capacity

Choose one closed elementary lattice face T(a) containing each original off-lattice site a, as in the preceding note. All three vertices are unoccupied, and distinct off-lattice sites have distinct assigned faces. The distance from a to every vertex of its assigned face is strictly below 1, since a is not a lattice vertex and the unit equilateral face has diameter 1, with equality from a fixed vertex only at the other vertices.

For every missing lattice vertex x in R (the N-element vertex set), define d(x) to be the number of assigned faces incident to x. Each such face has a distinct original off-lattice site a in the open unit disk about x. There are at most five one-separated sites in that open disk, excluding its center: if six or more existed, two consecutive angular directions would have a gap at most pi/3. Their radii r,s satisfy 0<r,s<1. By the cosine rule the squared distance is at most r^2+s^2-rs<1. For the strict inequality, if r>=s then s^2-rs<=0 and r^2<1; the other case is symmetric. This contradicts separation. Hence d(x)<=5. Also d(x)<=z(x), where z counts cyclic consecutive missing unit-neighbor pairs: an assigned face incident to x has both other vertices missing. Therefore

    d(x) <= min(z(x),5),
    sum_{x in R minus B} d(x)=3(n-m).

This argument does not require that every all-missing face be occupied or that the chosen assignment optimize anything.

## Local combinatorial capacity

Let c(x) be the number of consecutive occupied pairs and H(x)=1 if z(x)=0, zero otherwise. Then

    4c(x)+3min(z(x),5) <= 15+9H(x).

If z=0, c<=6 proves the bound. If all directions are missing, c=0 and z=6, giving equality. Otherwise both colors occur and z>0, so c+z<=4 (at least two mixed pairs), c<=3 (two consecutive missing directions remove at least three possible occupied pairs). Thus 4c+3min(z,5)<=c+3(c+z)<=15. In particular the inequality is valid for every binary mask, without a triangle-free assumption on the mask.

For independent finite sanity checking, this exact Python 3.13.5 command was executed with exit code 0:

```python
from itertools import product
from collections import Counter
counts=Counter()
for b in product((0,1),repeat=6):
    c=sum(b[i]*b[(i+1)%6] for i in range(6))
    z=sum((1-b[i])*(1-b[(i+1)%6]) for i in range(6))
    H=int(z==0)
    slack=15+9*H-4*c-3*min(z,5)
    assert slack>=0
    counts[(H,slack)]+=1
print(sorted(counts.items()))
```

Output: [((0, 0), 7), ((0, 1), 6), ((0, 2), 6), ((0, 3), 6), ((0, 8), 12), ((0, 9), 9), ((1, 0), 1), ((1, 8), 6), ((1, 16), 9), ((1, 24), 2)].

## Global count and exact optimality

Use F_i from the preceding note: elementary faces wholly in R with i vertices in B. F_3=0 by triangle-freeness; 6m=F_1+2F_2 and F_0+F_1+F_2<=2N by incidence. The injective assigned faces give F_0>=n-m. Hence

    F_2 >= 5m+n-2N.

Summing the local inequality, using sum c=F_2 (every face counted at its unique missing vertex; faces with two occupied vertices lie wholly in R), sum H=h, and the new bound on d, gives

    4F_2+9(n-m) <= 15(N-m)+9h.

Substitute the previous lower bound for F_2 and rearrange to obtain 26m+13n<=23N+9h. By the exact safe-hole shielding and strict diameter-cover deletion argument from MIXED-SITE-FACE-INJECTION.md, h<=tau-1 for the original optimizer. This is genuine fixed-cardinality global optimality, not optimality of a selected replacement configuration. The same uniform estimates N<=n+O(sqrt(n)) and tau=O(sqrt(n)) from that note prove the asymptotic ceiling 5/13.

## Scope and next gap

The argument retains all original sites in its hypotheses and does not claim that approximate phase membership suffices. It shows that any exact phase with occupancy exceeding (5/13+eta)n forces an original exact unit triangle for sufficiently large n (fixed eta>0). No root proof, no current native verification of this new counting argument. A separate geometric approach is still needed to force such occupancy or shorten an arbitrary triangle-free optimizer.
