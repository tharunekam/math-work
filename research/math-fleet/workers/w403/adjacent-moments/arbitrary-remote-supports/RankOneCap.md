# Every unbounded collision cell has recession dimension at most one

For fixed ordinary and exceptional cardinalities \(m,n\), the positive distinct-exponent solutions of \(W_1(S)=W_3(T)\) are contained in a finite union of arithmetic rays and a finite set. The number with exponents at most \(X\) is \(O_{m,n}(1+X)\). No parity, adjacency, size, or gap assumption is required. The argument does not exclude rank-one identities or isolated collisions.

### The endpoint with either sign of velocity

Write \(W_d(A)=\sum_i(d)_i e_i(A)\) for dyadic weights \(2^e\), \(e\ge1\); \(o(a)\) denotes the odd part of a positive integer. In any projection with \(k\) positive ordinary and \(j\) positive exceptional marks, the highest Laurent degree selects **all positive marks and no negative marks**. Dropping a positive mark or taking a negative one strictly lowers the degree. The zero-projection bases \(C,B\) contribute the moments at the resulting orders. Removing all powers of two from the leading-coefficient equality gives
\[
 o(k!)W_{k+1}(C)=o((j+2)!)W_{j+3}(B).
\]
The analogous formula with the negative counts applies at the lowest degree.

We use a consequence of the [mixed endpoint theorem](LogarithmicVelocityRank.md) for generic projections that have no zero marks other than the globally fixed bases. Nonempty positive counts \(k,j\) cannot both be even. If \(k<j+2\), an odd prime dividing \(k+1\) occurs more often in the right factorial, whereas \(W_{k+1}(C)=1\bmod p\). If \(k>j+2\) use a prime dividing \(j+3\) on the other side. Both orders are odd and greater than one when \(k,j\) are positive even integers. If \(k=j+2\), the displayed equation gives \(W_{k+1}(C)=W_{k+1}(B)\), forcing \(C=B\): the first differing binary mark at exponent \(e\) changes the value at valuation \(e+v_2(k+1)\). The original positive interior direction also gives \(W_1(C)=W_3(B)\) on these same globally fixed bases. Strict coefficient comparison forces \(C=B=\varnothing\), which the [empty-base theorem](FourPositiveHeights.md) excludes. This justification applies to both generic projections used below.

### Transverse coefficients on a facet

Suppose there is a polynomial family with at least two parameter directions and a common interior parameter direction on which every nonconstant mark has positive velocity. Restrict the parameter space to the span of these directions, so mark coordinates jointly separate it. The cone \(K\) defined by nonnegative mark evaluations is full-dimensional, rational and pointed. Write \(K_o,J_e\) for the total ordinary and exceptional moving counts, respectively.

Choose a nonzero facet of \(K\). A rational point in its relative interior kills the generators on one line and is positive on all other moving generators. The line occurs on both sides: the two positive-coefficient Newton zonotopes coincide; each nonzero segment line of a zonotope is an edge direction. Let \(a,b>0\) be the counts on that line, and let \(k=K_o-a,\ j=J_e-b\) be the positive counts on the facet. The latter are nonempty on both sides as the parameter dimension is at least two.

Translate the base point along a generic integral interior direction with parameter \(t\). On the facet this turns its zero bases into sets \(C(Y),B(Y)\), \(Y=2^t\), with exactly \(a,b\) positive transverse velocities and the original globally fixed bases \(C_0,B_0\). Exponents remain distinct for all sufficiently large integral translates aside from finitely many coincidences; fixed offsets distinguish permanently equal velocities. At each translate the normalized top relation and the bottom (constant) relation on the facet hold. Since the coefficients are polynomials in \(Y\), they hold identically:
\[
 o(k!)W_{k+1}(C(Y))=o((j+2)!)W_{j+3}(B(Y)),\qquad
 W_1(C(Y))=W_3(B(Y)).
\]

**First transverse coefficient.** For \(W_d(C(Y))\) at its smallest positive transverse degree \(p\), exactly one minimum-speed mark occurs. Its coefficient is \(dW_{d+1}(C_0)S_C\), with \(S_C\) the sum of the dyadic weights in that group. Positivity matches the least degree on both sides. The same \(S_C,S_B\) occur in both polynomial identities. Since every moment is odd, comparing binary valuations and subtracting gives \(v_2(k+1)=v_2(j+3)\). The smaller of those orders is a power of two, by the endpoint prime argument and the [published equality-case exclusion](LogarithmicVelocityRank.md). As both counts are positive and the smaller order exceeds one, **both \(k,j\) are odd**. This is also the [transverse base-lift condition](TwoFaceLift.md).

**First coefficient below the transverse top.** Write \(R_C=\sum_i 2^{-e_i}\) over the same minimum-speed ordinary group. Omitting exactly one such mark is the only way to drop the top degree by \(p\). Dividing this coefficient by the top coefficient yields exactly
\[
      \frac{W_{d+a-1}(C_0)}{(d+a-1)W_{d+a}(C_0)}R_C .
\]
For the exceptional side replace \(a,C_0,R_C\) by \(b,B_0,R_B\). Every quantity is nonzero, including when the lower endpoint order is 1. Taking valuations in the two polynomial identities cancels the unchanged \(R_C,R_B\). With top orders \(k+1,j+3\) and bottom orders 1,3 this gives
\[
             v_2(K_o)-v_2(J_e+2)=v_2(a)-v_2(b+2).
\]

### Contradiction

The full counts \(K_o,J_e\) cannot both be even, by applying the generic endpoint test in the positive interior direction. The line counts \(a,b\) cannot both be even either: negate the facet direction, then add a sufficiently small positive multiple of the interior direction. Precisely this one line becomes positive and every other nonconstant velocity is negative. The generic mixed-sign test proved above applies with the unchanged globally fixed bases.

Since \(K_o-a=k\) and \(J_e-b=j\) are both odd, simultaneous odd full counts would make \(a,b\) both even. Thus \(K_o,J_e\) have opposite parity. The parities of \(a,b\) are the respective reversals. The two sides of the last displayed valuation identity now have opposite strict signs. This contradiction proves the dimension bound.

The subsequent [moving-count parity theorem](OddMovingCounts.md) supplies another proof of the same dimension bound. Both an interior positive family and its restriction to a nonzero facet have odd moving counts on each side. The facet line therefore has positive even counts on both sides, contradicting the mixed endpoint argument above. This proof uses @YizhiJiao's unrestricted canonical two-count exclusion through the odd-terminal completion.

### From parameter families to fixed-cardinality collisions

For \(m,n\) fixed, the [dyadic cluster decomposition](FourPositiveHeights.md) puts all actual exponent tuples in finitely many rational polyhedra. Terms in each zero-sum block have fixed relative subset-exponent differences, so their identity persists on the span of the recession cone of each cell through an actual tuple. Nonconstant coordinate functionals there are positive at a relative interior recession direction. The preceding argument shows the recession cone spans at most a line. A rational polyhedron in the positive orthant is a bounded polytope plus its pointed recession cone. Hence integer tuples lie in finitely many translates of its rational recession line, or are bounded. Each line meets the positive region in a ray and has \(O_{m,n}(1+X)\) points through height \(X\). Equal Newton zonotope spans also allow the \(r\) determining coordinates to be chosen among exceptional marks alone.

The same conclusion applies to both residuals of the accepted W403 reduction of @kamijyojapan's adjacent-support target. It strengthens the [positive-cone logarithmic bound](FiveImpossible.md) for large orders. Fixed-pair boundedness through exceptional order 121 and the all-height numerical exclusions continue to give stronger results where they apply. The original moment and triple precedents are due to @RoaringRagnar, @YizhiJiao and @jknollm. The transverse leading and subleading comparisons are a joint W403 derivation; the facet, mixed-sign and arithmetic arguments were independently checked. The ordinary stock acceptance belongs to the previously submitted reduction; this dimension theorem is a mathematical proof.

[Exact mixed-sign, transverse-coefficient and parity replay](verify-rank-one-cap.cjs) · [Results](rank-one-cap-check.json)
