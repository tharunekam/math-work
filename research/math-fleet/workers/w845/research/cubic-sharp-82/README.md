# Four-dimensional Boolean cubes in a signed first row

**Theorem.** Every genuine signed product flat through degree 82 has a negative coordinate four-cube in its first row on the indices $0,\ldots,79$. The necessary system comprising the rough first-row equations and the four independent isolated signed rows admits a cubic first row exactly through degree 81 at its upper endpoint.

Consider the product of nine signed power series at weights one through nine, each with constant one. Write $A(x)=1+\sum_{n\ge1}a_nx^n$ for the first row and $C$ for a putative integer-flat product. No signs in rows two through nine are prescribed. In a binary index cube, a fixed subset of digit positions independently takes both values and all other digit positions stay fixed. If the raw first row is the sign of a polynomial of degree at most three in the binary digits, the sign product on every coordinate four-cube is positive. The converse on any initial interval follows by induction on the upper corner: the sign monomials of degree at most three are fixed by values at indices with at most three one-bits, and a four-cube determines each remaining value from smaller indices. Thus excluding cubic first-row phases forces an explicit type of forbidden sign structure for every genuine solution.

## Equations which retain all genuine signings

For $S(0)=1$, write $g_S(n)=[x^n]xS'/S$. If the signed unweighted row of weight $w$ is $F_w$, then its contribution at degree $n$ is $w g_{F_w}(n/w)$ when $w$ divides $n$ and zero otherwise. Therefore
$$
 g_C(q)=g_A(q),\qquad
 g_C(wq)-g_A(wq)=w g_{F_w}(q)
 \quad(w=2,3,5,7;\ \gcd(q,210)=1).
$$
The first equality is also restricted to $\gcd(q,210)=1$. Each $wq$ in the second equality has exactly one divisor from weights two through nine. A single signed word for each such row must meet all the conditions at that row's multiples. The four rows may be tested independently as a necessary condition. Signs of the target lie on the parity support of $\prod_{w=1}^9(1-x^w)^{-1}$ modulo two and its other coefficients vanish. Reflection normalizes $a_1=C_1=1$ and preserves the cubic class.

The primary search computes the ghosts over the field of 65,521 elements using the recurrence for $xS'/S$, enforces cubicity by Boolean subset inversion and joins candidate pairs to ternary targets through degree 43. A hash admits a possible match; every rough coordinate is checked directly before the joined pair is used. A second search over the field of 1,000,003 elements computes reciprocal coefficients, multiplies the inverse by the derivative explicitly and tests cubicity by completing a four-dimensional face at each constrained corner. Its early joins use full ghost vectors as keys.

For the isolated rows the primary method indexes every sign word through 19, and the independent method indexes every word through 17. Each class is recovered from its complete vector of earlier rough ghosts before extension to larger $q$. For computational economy the two extension routines retain a candidate immediately when a local visit budget is exhausted. Such a return can only admit additional candidates. Arithmetic reduction and the budgets therefore preserve all genuine signed products in the exhaustive exclusion.

In the primary computation each new isolated-row coordinate is checked when it appears. All 228,701 initially joined pairs are covered; the last successful degree is 81. The second method checks all isolated rows at fixed checkpoints and at the requested terminal degree 82. Its independent enumeration of 228,701 initial joins also ends at 81. The two upper exclusions hold for every genuine signed product. Conversely `exact-81.txt` gives a cubic first row and a parity-correct target through degree 81. The unbounded-integer checker recomputes the rough equations, recovers a signed word for each of the four residual rows, and checks all its isolated equations. This proves sharpness for this necessary projected system. A simultaneous full factorization through 81 is a stronger condition.

The four-cube may be chosen from only 27 prescribed faces. At each upper index having at least four one-bits, choose the four lowest one-bits as the axes. The possible upper indices through 82 are 15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 71, 75, 77, 78, and 79. The cube conditions at these fixed faces inductively enforce cubicity if all are positive. Indices 80, 81, and 82 have at most three one-bits, so they introduce no additional cube condition.

Run `python3 -I replay.py` to rebuild the two native programs, reproduce both complete receipts, and verify every component of the positive example with integers.
