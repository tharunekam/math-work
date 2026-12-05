# At most 22 empty squares in a 304-edge seven-cube

A square-free subgraph of \(Q_7\) with 304 edges has at most **22**
empty coordinate squares. The argument combines the directional
bounds in *q7_empty_profile.md* with the complete six-cube
maximizer catalogue. It does not require a classification of the
seven-dimensional maximizers.

## Two adjacent maximal facets

Suppose there are \(N\ge23\) empty squares. The directional profile
must be \(42,42,44,44,44,44,44\). Call the two light axes 0 and 1.
There are at most ten empty squares omitting each of them. Each
light direction splits into a 132-edge facet and a 130-edge facet.
Orient both light coordinates so that their upper facets are the
132-edge ones.

Let \(P\) be their common five-face and \(P_A,P_B\) their other
five-faces. Write \(U,V\) for the upper rung sets along the two light
directions. These are subsets of the 32 sites of the remaining
five-cube. For example if \(U\) lies in the facet with coordinate 0
fixed to one, then it records edges in direction 1 there. The lower
rungs parallel to \(U\) have \(42-|U|\) sites, so their absent sites
\(D_A\) have cardinality \(|U|-10\). Similarly \(|D_B|=|V|-10\).
A lower crossing parallel to \(U\) is between the unknown fourth
five-face and the known five-face \(P_B\) of the *other* upper facet.
Thus its possible transverse empty squares are bounded by the number
of cube edges induced by \(D_A\) that are missing from \(P_B\).
Use \(P_A,D_B\) for the corresponding bound in the other direction.

Let \(t\) be the number of empty squares parallel to axes 0 and 1,
and let \(z\) be the number of empties avoiding both axes. Write
\(a,b\) for the numbers avoiding axes 0 and 1 separately. Then
\(N=t+a+b-z\), with \(a,b\le10\), so \(t\ge3\). The 32 light-pair
squares have 84 retained edges in total, so \(t\le4\). All empties
avoiding a light axis lie in its lower 130-edge facet, since its
upper facet is extremal and covered. Of those omitting axis 0,
the transverse ones involving axis 1 number \(a-z=N-t-b\ge13-t\).
The same lower bound holds on the other side. In particular, each
of the two missing-edge counts just described must be at least
ten for \(t=3\), or nine for \(t=4\).

## A bound on the lower rung choices

Let \(Z\) be the complement of \(U\cup V\), \(h=|Z|\), and
\(W=U\cap V\). The \(t\) empty sites form a subset \(E\subseteq Z\)
contained in both \(D_A\) and \(D_B\). Each site of \(W\) must lie
in at least one of \(D_A,D_B\), since all four edges would otherwise
be present. Assign each site of \(W\) to one containing set. This
partitions it as \(W_A\sqcup W_B\). Each side has the mandatory
sites \(E\cup W_A\) or \(E\cup W_B\). The total number of additional
absences with multiplicity is
\[
 f=|D_A|+|D_B|-2t-|W|=12-2t-h.
\]
Consequently \(t\le h\le12-2t\). Enumerate \(E\) and every split
\(f_A+f_B=f\) into nonnegative integers. Cardinalities determine
\(k=|W_A|=|U|-10-t-f_A\) and the complementary size of \(W_B\).

Let \(J_A\) be the missing-edge graph of \(P_B\) and \(J_B\) that
of \(P_A\). Both have maximum degree at most three. This follows
from the minimum degree three of the 132-edge six-cube graphs,
or can be checked directly in each input five-face. Each additional
site increases the number of induced missing edges by at most three.

For \(x\in W\) and either \(J=J_A,J_B\), define
\[
 w_J(x)=\deg_J(x,W)+2\deg_J(x,E).
\]
For any \(X\subseteq W\),
\[
 |J[E\cup X]|\le |J[E]|+\tfrac12\sum_{x\in X}w_J(x).
\]
The cross terms to \(E\) are counted exactly, and twice the
number of internal \(X\)-edges is at most the sum of their degrees
into \(W\). The \(k\) largest \(J_A\)-weights therefore bound the
\(A\) contribution; the \(|W|-k\) largest \(J_B\)-weights bound the
\(B\) contribution. For the sum of the two bounds use instead
\(\sum_W w_{J_B}\) plus the \(k\) largest differences
\(w_{J_A}-w_{J_B}\). This uses the fact that the assigned subsets
are complements. Include the constants \(|J_A[E]|,|J_B[E]|\) and
the gains \(3f_A,3f_B\). The smaller true count is at most both
individual upper bounds and half the joint bound, rounded down.

## Complete finite check

For each of the 122 six-cube maximizer classes, choose a splitting
axis and which five-face is shared. Apply every translation and
permutation of its five coordinates. Among the images with least
shared-facet mask, retain every distinct pair consisting of the
other facet and its rung set. This includes all relative positions
of two adjacent marked facets, since any common five-face may be
moved to the least mask and all isometries reaching it were retained.
Interchanging the two marked facets is harmless.

In each of the five remaining directions the fourth five-face must
supply 44 minus the counts in the three known five-faces. Each
result must be between zero and 16, and their sum must be at most
56. Apply these necessary tests, then the integer bounds above.

| Empty light-pair sites \(t\) | Jointly absent upper sites \(h\) | Tested cardinality splits | Largest upper bound for the smaller transverse count | Required |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 14,184 | 9 | 10 |
| 3 | 4 | 166,896 | 9 | 10 |
| 3 | 5 | 592,520 | 9 | 10 |
| 3 | 6 | 708,740 | 8 | 10 |
| 4 | 4 | 13,908 | 6 | 9 |

Every row excludes the required count. The program also checks the
maximum missing degree used in the gain estimate. Its input format
and cube geometry are shared with *q6_extremal_orbits.cpp*.

```bash
g++ -std=c++20 -O3 -Wall -Wextra -pedantic q7_empty_corner.cpp -o q7_empty_corner
./q7_empty_corner q6_132_classes.txt
```

The full output is in *q7_empty_corner.txt*.
