# Four-dimensional Boolean cubes in a signed first row

**Theorem.** In any genuine signing flat through degree 83, a coordinate four-cube of binary indices in $0,\ldots,83$ has negative product in the raw first row. In particular this row does not agree through degree 83 with $(-1)^{f(n)}$ for any polynomial $f$ of degree at most three on the binary digits.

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

Both searches check all four isolated rows through degrees 43, 47, 53, 59, 67, and 79, as well as later checkpoints if reached. They enumerate 228,701 pairs at the initial join in each field. The furthest candidate had degree 82 in both runs. Therefore flatness through degree 83 forces a negative four-cube in the actual first row. The source of the primary method includes a separate optional direct factorization routine. The recorded zero argument disables that extra test.

The two rows in `exact-81.txt` are a cubic raw and a parity-correct ternary target satisfying every rough equation through 81. The independent integer checker constructs a signed row at each of weights 2,3,5,7 satisfying every one of its isolated equations through 81. It verifies these independently with integer Newton coefficients and recomputes cubicity by Boolean subset inversion. These are necessary projected conditions. A genuine simultaneous signed nine-factor product through 81 is a separate condition. The degree-82 example printed in `primary.txt` meets the checkpointed conditions but fails the new weight-two equation at $2\cdot41$.

Run `python3 -I replay.py` to rebuild both native solvers, compare the complete stdout to both receipts, and reconstruct the integer positive example.
