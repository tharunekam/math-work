# A first row formed by one or two arcs of a rotation

Take nine unit-constant signed rows of weights 1 through 9 as in the normalized signed partition problem. Mark those positive indices $n$ where the first raw sign is negative. Assume membership has the form $\{n\alpha+\beta\}\in E$ on the indicated prefix, where $\alpha,\beta$ are real and $E$ is a union of at most $k$ arcs of the circle. There are no restrictions on the other eight rows.

| Number of arcs $k$ | First degree ruled out for a ternary integer product | Last degree achievable in the necessary ghost test |
|---:|---:|---:|
| 1 | 67 | 66 |
| 2 | 71 | 70 |

The examples in the last column satisfy the necessary identities at every rough site through their indicated degrees. They have exact integer witnesses, but no assertion about their factorization into all nine rows is needed. This covers arbitrary arc lengths and rational or irrational rotations, including wraparound, independent endpoint conventions, and arbitrary phase. A first row that agrees with one of these patterns on the prefix is ruled out even if it later departs from that pattern.

## Necessary frequencies

Write $U(G)=xG'/G$. At every index coprime to 210 the ghost coefficients $[x^n]U(C)$ of a nine-row product agree with those of the first row. Every proposed ternary target $C$ has a freely signed coefficient at each odd site of the ordinary partition parity $\prod_{w=1}^9(1-x^w)^{-1}\bmod 2$ and zero on the other positive sites. Search over every such word. Arithmetic modulo an integer gives necessary exact congruences. If the congruence search is empty, equality over the integers is impossible.

## Finite rotation choices

Absorb the phase into $E$. In a fixed cyclic order of the $H$ points $\{n\alpha\}$, a finite word is obtained from at most $k$ arcs precisely when it has at most $2k$ cyclic sign changes. The order changes only at fractions with denominator at most $H-1$, since a tie requires $(i-j)\alpha$ integral. On each open complementary interval the order is fixed. At a boundary slope, coincident points have the same membership. Choose disjoint neighborhoods of the distinct residue classes and perturb the slope slightly; the order of classes and the signs of every member can be preserved with the same number of arcs. Thus open-cell enumeration covers tied cases as well. Singletons, empty arcs, and full circles are included by the same cyclic-change test.

## Two finite checks

The first enumeration uses consecutive Farey mediants, on the slightly finer breakpoints of denominators through $H$. Through degree 43 all parity-compatible target signatures have distinct 64-bit hashes. The program verifies this cardinality, then checks actual congruences for each raw prefix which passes the hash filter. A true equality always passes the filter. The later recursion uses the necessary congruences modulo $2^{64}$. Upon inserting a new orbit point between neighbors with signs $l,r$, the change count increases by $[l\ne s]+[s\ne r]-[l\ne r]$. Both new signs and all admissible target signs are tested.

The second computation uses the different modulus 65521. Its initial 31-degree catalogue contains full tuples of inverse-series times derivative samples modulo that modulus. It enumerates signs in circular order and uses no hashed signatures for equality. It samples to the right of each fraction with denominator at most $H-1$ by adding $1/(4H^3)$, less than the distance to the next distinct breakpoint. It exhausts all 1,328 cells through 67 for one arc and all 1,494 cells through 71 for two arcs. The reported search counts are 4,623,468 and 159,450,434 deeper recursion visits. Both computations have no surviving pair at the degree ruled out.

An independent Python search checks the positive examples below the thresholds using unbounded integer arithmetic at every rough site. It reconstructs slopes $2/71$ and $3/83$ for the listed first-row words. These certify sharp thresholds for this necessary-signature test.

Run **python3 -I replay.py** in this directory. A C++17 compiler named **g++** is required. The checked transcripts are in **primary-one.txt**, **primary-two.txt**, **independent-one.txt**, **independent-two.txt**, and **exact-examples.json**.
