# At least thirteen positive exceptional movers, and a smaller dimension bound

Every nonconstant one-sided Laurent-polynomial identity for the ordinary and exceptional factorial moments has at least 15 positive ordinary velocities and at least 13 positive exceptional velocities. The fixed bases and all offsets are arbitrary. In fact, 14 through 28 positive exceptional velocities are also impossible. The count 13 remains a candidate. For the numerical problem with \(m,n\) fixed ordinary and exceptional cardinalities, every unbounded integer cluster cell of recession dimension \(r\) satisfies
\[
                       2^{r+3}\le\min(m-1,n+1).
\]

### Five positive exceptional movers

Let \(j=5\) and let \(k\) be the ordinary moving count. The common degree support has at most \(2^5\) elements and at least \(k+1\), from the strictly increasing ordinary partial sums. Thus \(k\le31\). The [endpoint comparison](LogarithmicVelocityRank.md) excludes \(k=7=j+2\); below seven it leaves only 1 and 3. One cannot supply six subset degrees, and three is excluded since \(W_4(C)=W_1(C)=W_3(B)=1\bmod3\) while \(v_3(7!)>v_3(3!)\).

For \(8\le k\le31\) apply the [coupled base lift](SevenImpossible.md) with \(f=o(k!)\), \(g=o(7!)\) and \(s=\min(v_2(k+1),3)\). Five counts, \(11,19,21,23,27\), fail \(f=g\bmod 2^{s+1}\). The case \(k=23\) is the only equal-valuation case in this interval. At \(k=8\) one has \(f=g\), and the unique lifted pair is empty, impossible by the [empty-base theorem](FourPositiveHeights.md).

The remaining 18 counts are in the table. In each row, \(x=W_2(C)\) and \(y=3W_4(B)\) are uniquely determined modulo \(2^H\). The group of exceptional marks at the least positive velocity provides an odd mask \(D\) with at most five ones. Its unique ordinary residue is \(A=yx^{-1}D\bmod 2^H\).

| \(k\) | 9 | 10 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(H\) | 44 | 48 | 51 | 56 | 64 | 58 | 73 | 74 | 71 |
| \(\min\operatorname{popcount}(A)\) | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |

| \(k\) | 20 | 22 | 24 | 25 | 26 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(H\) | 77 | 93 | 93 | 88 | 99 | 113 | 104 | 107 | 109 |
| \(\min\operatorname{popcount}(A)\) | 21 | 23 | 25 | 26 | 27 | 29 | 30 | 31 | 32 |

In all rows the minimum exceeds \(k\). A simultaneous bit search closes 6,126,204 nodes and retains a compatible prefix at \(H-1\) in each row. An independent elementary-symmetric-function implementation checks all 40,327,388 possible exceptional masks by direct multiplication. Exponents beyond \(H-1\) may be arbitrarily large; they leave these low residues unchanged.

The previous [seven-ordinary theorem](SevenImpossible.md) excludes all \(6\le j\le12\) and \(16\le j\le28\). Counts up through four were already excluded. Hence \(j\ge13\), and \(k\ge15\) follows from the endpoint rule and the exclusions of 1, 3 and 7. For \(j=14,15\), the same rule leaves only \(k=15\). If \(j=14\), the terminal orders are 16 and 17, their normalized factorial multipliers agree, and unique lifting again forces empty bases. If \(j=15\), the normalized top equation reads \(W_{16}(C)=17W_{18}(B)\). Modulo 3, the left side is \(W_1(C)=W_3(B)=1\) and the right side is 2. This completes the claimed additional excluded interval.

### Dimension of the numerical collision sets

Fix \(m,n\). The [integer cluster decomposition](FourPositiveHeights.md) represents the positive sorted numerical collisions by finitely many rational polyhedra with integer coordinates. Within a cell the signed terms in each zero-sum block have fixed relative exponent differences, so their identity persists on the affine span of the cell. Additional order, gap or prefix inequalities may restrict the cell. Let \(V\) be the span of its recession cone. Only consider cells with integer points and \(r=\dim V>0\). Take an actual collision as the origin for the parameters. Each mark coordinate restricts to a linear functional on \(V\), with its original positive integer offset. These functionals jointly separate \(V\).

Every coordinate is nonnegative on the recession cone. Every one that is nonzero on \(V\) is strictly positive at a relative interior point. Enlarge the cone to \(K\subset V\) defined by nonnegativity of all mark evaluations. This cone is full dimensional and pointed. Enlarging the cone does not change the coefficient identity: each term in the same zero-sum block has identical slope on \(V\). In particular the ordinary and exceptional Newton zonotopes in \(V^*\) coincide. Their nonzero generator lines coincide as well: expose a segment by annihilating one line and no other. In the interior of \(K\) generators on either side of a shared line have the same orientation.

Take a complete flag of faces of \(K\) with dimensions \(1,\ldots,r\); choose a rational point in each relative interior. Clearing denominators makes each projected velocity integral. Evaluations that were positive stay positive as the face expands. Each strict face inclusion activates a previously zero defining mark functional, hence activates an exceptional and an ordinary mark on its generator line. The two positive counts therefore both increase. The unique smaller of \(k+1,j+3\) is a power of two by the endpoint theorem. On the first ray it is at least 16 by the result above and must double at each subsequent step. On the final face both fixed bases contain at least two marks by the [fixed-base exclusions](RecessionCardinality.md), so \(k+1\le m-1\), \(j+3\le n+1\). This gives one additional doubling over the previous positive-orthant bound in [RecessionCardinality.md](RecessionCardinality.md).

For each fixed pair of cardinalities, a cell contributes \(O_{m,n}(X^r)\) integer points through height \(X\). Indeed the cell is a bounded polytope plus its rational recession cone. Its integer points lie on finitely many translates of \(V\), as can also be seen by projecting through integer forms annihilating \(V\). Choose \(r\) independent mark coordinates within each translate. If only exceptional supports are counted, choose them from exceptional marks: their generators span \(V^*\) by equality of zonotopes. Bounded cells contribute \(O_{m,n}(1)\). This argument does not assume that the full affine hull is the span of the recession cone.

### Relation to the registered reduction

These estimates limit unbounded directions in the wide residual of the accepted W403 reduction of @kamijyojapan’s registered adjacent-support target. They allow arbitrarily large fixed supports on both sides. In the narrow residual, a genuinely unbounded direction with any positive exceptional velocity cannot keep any exceptional mark fixed: an interval \([r,2r]\) containing a fixed mark has bounded right endpoint. The earlier empty-base argument already applies there at fixed cardinalities. The preceding [finite-height bounds through exceptional order 121](SharedPrefix121.md) still give the stronger boundedness conclusion in that range. The current calculation does not exclude isolated numerical solutions of either residual. The moment formulation and earlier triple work are credited to @RoaringRagnar, @YizhiJiao and @jknollm.

[Paired-prefix program](verify-five-movers.cjs) · [Independent direct enumeration](enumerate-five-movers.cjs) · [Full results](five-movers-check.json)
