# Positive rational functions with pair sums supported on three geometric places

Let \(a_1,\ldots,a_n\) be distinct rational functions on \(\mathbf P^1\), positive and finite at the same specialization. Write \(e_{ij}=a_i+a_j\) for \(i\ne j\). Allow common scaling of the tuple and assume the divisor of every ratio of two edges is supported on a finite geometric set \(S\). This condition holds if all original pair sums are \(S\)-units.

**Result.** If \(|S|\le3\) and the tuple is not projectively constant, then \(n\le4\). The rank-at-least-three part is a reproducible finite rational linear-algebra census. The proof works for three arbitrary complex places and a specialization where the given edge functions and vertex functions take positive real values. A positive real specialization of rational functions over \(\mathbb Q\) is a special case. Three geometric places can include infinity. One irreducible polynomial over \(\mathbb Q\) of degree \(m\) contributes \(m\) geometric places. The result by itself puts no degree-independent bound on a family supported on two arbitrary rational irreducibles.

The program also excludes rank-at-least-three positive five-vertex tuples over \(\mathbb Q(t)\) separately for each of eight fixed two-polynomial supports consisting of \(t\) and one rational irreducible quadratic. These examples have four geometric places after infinity is included. Rank two for such a two-irreducible support follows from the independent pencil argument in `../construction/function-field-pencils.md` after clearing the common denominator and removing the common polynomial gcd. These measurements do not establish a universal two-irreducible classification or the integer Erdős bound.

## Uniform height bound for four vertices

Four distinct vertices give a matching identity

\[
 (a+b)+(c+d)=(a+c)+(b+d).
\]

The relation has no vanishing proper subsum. A singleton would give a zero edge, and three terms could vanish only if the fourth did. Two same-side positive edges cannot cancel at the common specialization. Cancellation between sides would force equality of two distinct vertices. Any pair of edges of a tuple of size at least four is in one such identity. For disjoint edges put them on the same side; for adjacent edges introduce a fourth vertex and put them on opposite sides.

Place the four edges on a common projective denominator and remove all base points. They become four sections of \(\mathcal O(D)\) with no common zero. Their projective map has degree \(D\) in this representation. At every point outside \(S\) the section orders are equal because edge ratios have trivial divisors there. The common minimum order is zero, so no section has a zero outside \(S\). The span of the four sections has dimension at most three.

When the dimension is three, every triple is a basis because the unique relation has four nonzero coefficients. The Wronskians obtained by omitting any one section are proportional by a nonzero constant. Their common Wronskian is a nonzero section of \(\mathcal O(D)^{\otimes3}\otimes K^{\otimes3}\), hence has total vanishing degree \(3D-6\). Indeed a change of trivialization by a scalar function multiplies the determinant of derivative rows of orders 0, 1, 2 by the cube of that scalar function; change of local parameter contributes the Jacobian cubed. The Wronskian of three linearly independent rational functions is nonzero in characteristic zero. At each \(P\in S\) omit a section of order zero and differentiate the other three. Each term in the determinant has order at least the sum of the four original orders minus \(0+1+2\). Summing over \(S\) gives

\[
 3D-6\ \ge\ 4D-3|S|,\qquad D\le3(|S|-2).
\]

When the span has dimension two, there must be at least three projective directions among the four sections. Only two directions would force a vanishing proper subsum by grouping the terms in each independent direction. A basis of the two-dimensional span is basepoint-free, so its quotient gives a degree-\(D\) map to \(\mathbf P^1\). Three distinct fibers are supported on \(S\). Their total ramification is at least \(3D-|S|\), while Riemann–Hurwitz gives total ramification \(2D-2\). Thus \(D\le |S|-2\). In dimension one all ratios are constant. The height (degree of the reduced map to \(\mathbf P^1\)) of any individual pair of sections is at most \(D\). This proves the required height bound for any edge ratio in the original tuple, including ratios of edges in different pairs of a larger tuple.

## Finite census of rank at least three

Assume that five positive vertices exist and some three vertices are linearly independent over the constant field. Choose four vertices containing such a triple. Their six sums span their four vertices because \(2a=(a+b)+(a+c)-(b+c)\). The three complementary-edge decompositions all add to \(T=a+b+c+d\ne0\). After quotienting the span by the line through \(T\), each decomposition gives at most one direction, so at least two decompositions together have span three. Label their edges \(a+c,b+d,a+d,b+c\) and normalize \(a+c=1\). Any larger rank-at-least-three tuple contains five vertices with these properties.

Map an arbitrary triple of geometric places to \(0,1,\infty\) by a complex Möbius change of parameter. Write \(e\) for an edge after normalization. The height bound gives

\[
 e=c\,t^i(t-1)^j,\qquad
 \max\{\max(i,0)+\max(j,0),\; -\min(i,0)-\min(j,0)\}\le3.
\]

There are 37 admissible shapes after suppressing nonzero constant coefficients. Multiplication by \(t^3(t-1)^3\) embeds them into integer vectors of polynomial coefficients. Write \(E\) for the vector representing 1. To find every rank-three four-cycle, project the other shape vectors modulo \(E\). Group distinct projected vectors in each distinct plane determined by a pair. Enumerate every triple in such a plane. If the three original vectors are independent and \(E\) is in their span with three nonzero coefficients, solving for the coefficients recovers the complete unique four-term relation. A rank-three cycle must appear this way. Two of the four shape vectors cannot be proportional in a rank-three cycle, since then its relation space would already contain a two-term relation. For each circuit choose each of the other three entries as the partner \(b+d\) of \(a+c=1\). Interchanging the remaining two amounts to interchanging the role of the two sides of the cycle and preserves existence of an extension.

For an ordered four-cycle put \(U=a-b=(a+c)-(b+c)\) and \(V=c-d=(a+c)-(a+d)\). Then \(T,U,V\) are independent; they span the same three-dimensional space as the four edge vectors. For a fifth vertex \(e\) put

\[
 Z=(a+b)-(c+d),\qquad A=(a+e)+(b+e),\qquad B=(c+e)+(d+e).
\]

The remaining equation is \(Z-A+B=0\). For each of \(H=T,U,V\) enumerate all differences of terms \(P-Q\) across decompositions \(P+Q=H\) into nonzero scalar multiples of allowed shapes. For \(U\) the two terms are \(a+e,-(b+e)\), and for \(V\) they are \(c+e,-(d+e)\). When the two shapes are independent, the coefficients are uniquely determined by the linear system. The two orders give the two possible differences. When the shapes are proportional, \(H\) is a shape, and the possible differences lie on the entire line through \(H\). Allowing both zero-term endpoints at this stage only enlarges the search. Thus the possible values for each of \(Z,A,B\) are a finite list and possibly a single full line through \(T,U,V\), respectively. Select one list entry or the available free line in each position. Since \(T,U,V\) are independent, the single vector equation fixes every chosen free coefficient uniquely when it has a solution. This also proves that all coefficients of the enumerated solutions are rational after a complex Möbius substitution, even when arbitrary complex coefficients were allowed initially.

Recover \(X=(T+Z)/2=a+b\) and \(Y=T-X=c+d\), followed by

\[
 a=(X+U)/2,\quad b=X-a,\quad c=(Y+V)/2,\quad d=Y-c,\quad e=(A-X)/2.
\]

The program verifies distinctness of these five vertices, nonvanishing of every edge, and membership of every edge direction in the shape set. The enumeration without sign pruning gives 84 cycle orientations and 96 five-vertex orientations passing these algebraic checks. In **every one of the 96**, two edge vectors have a constant negative rational ratio. This excludes common edge positivity for any complex substitution with real edge values, even if the Möbius transformation changed the real locus. Over the ordinary real parameter line a separate run retains only cycles positive in some chamber of \(\mathbb R\setminus\{0,1\}\); it gives 24 cycles and no edge-positive five-vertex orientation. The counts refer to enumerated orientations and do not count isomorphism classes.

The sign obstruction excludes genuine algebraic solutions. For one orientation the five polynomials, scaled by 2, are

\[
 t^2+t-1,\quad t^2-3t+1,\quad t^2-t+1,\quad -t^2+3t-3,\quad -t^2+t+1.
\]

Their restricted sums have only the finite polynomial factors \(t,t-1\), while two of their sums are \(-2\) and \(2\).

## Rank two for three arbitrary complex places

Use the common positive specialization \(t_0\) to write vertices as \(a_i=c_i(U+u_i V)\) for basis functions satisfying \(U(t_0)=1, V(t_0)=0\) and constants \(c_i=a_i(t_0)>0\). Project the finitely many complex slopes \(u_i\) by a real-linear map to \(\mathbb R\) separating distinct slopes. Two consecutive groups of distinct projected slopes, of sizes \(m_j,m_{j+1}\), yield at least \(m_j+m_{j+1}-1\) distinct weighted-average slopes strictly between them. Indeed the weight ratios from distinct positive \(c_i\) in each group have at least this many values by monotonicity along a staircase in the product of the two ordered sets. The disjoint open intervals together yield at least \(n-1\) pair-sum directions. A nonconstant map associated with \(U,V\), after removing base points, pulls back the zero of every such direction to a nonempty fiber. Each fiber is supported on \(S\), since a ratio of that edge to another direction has a zero at every point of the fiber. Distinct directions give disjoint fibers. Consequently \(|S|\ge n-1\), establishing the remaining case of the three-place result.

## Reproduction and the rational quadratic tests

The frozen SHA-256 of `function-field-three.py` is `c5e8942f1a09b83f567e684f812cf4bc5dfa2bc9ce862852f4f440a99b0f3c04`. Run `python -B function-field-three.py` for real-chamber pruning and `python -B function-field-three.py --ignore-signs` for the complex proof's unpruned census. `function-field-receipts.jsonl` binds each original run to actual source bytes, command, UTC timestamps, wall-clock duration, exit status, exact output SHA-256 and parsed output. `function-field-receipts.py` reproduces the ten runs; timings will vary.

For the eight rational quadratic tests the available shapes are \(t^iQ(t)^j\) with \(Q\) the fixed monic irreducible quadratic. Positivity is tested on all real sign chambers of \(tQ(t)\), using rational samples; closed endpoints can be ignored by continuity. The two conjugate roots of \(Q\) have equal orders because the functions are rational over \(\mathbb Q\). Use weight 2 for \(j\) in the numerator and denominator degree, and bound each degree by \(3(4-2)=6\). This gives 67 normalized shapes. Each of the eight rows had zero positive-edge five-vertex orientations. Positive-cycle counts are listed below.

| \(Q(t)\) | \(t^2+1\) | \(t^2-2\) | \(t^2+t+1\) | \(t^2+t-1\) | \(t^2+t+2\) | \(t^2+t+3\) | \(t^2+3t+1\) | \(t^2+4t+1\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Positive cycles | 12 | 20 | 12 | 8 | 4 | 4 | 4 | 4 |

A separate exhaustive graph computation in `function-field-units.py` restricts the vertex family to contain 0 (and be nonprojectively constant), with the remaining vertices positive at a common real parameter and all edge divisors supported on \(0,1,2,3,4,5,\infty\). Here each nonzero vertex itself is an S-unit. Normalize an anchor to 1. The fibers of a nonconstant \(h\) over \(0,-1,\infty\) are supported on the seven places when \(h,1+h\) are S-units, so the Riemann–Hurwitz count above bounds its degree by \(7-2=5\). Every possible scalar in such an \(h=cP/Q\) is recovered from a third root where \(cP+Q\) vanishes, or from leading-coefficient cancellation if \(cP+Q\) is constant. Distinct constant vertices are limited by ratios of the scalar coefficients for a single exponent pattern, because a nonconstant vertex is present. Connect two listed units whenever their sum is an S-unit and run exact clique search in all seven real sign chambers. `function-field-six.jsonl` reports 414 nonconstant unit shapes with coefficients, 210 exponent patterns, and maximum size 7 **including the zero vertex**, in each chamber. This auxiliary test imposes the extra zero anchor and does not bound general positive tuples on those seven places.

## Independent rerun

A separate reviewer inspected the four-cycle normalization, shape enumeration, quotient-plane construction, free-coefficient systems, and the negative-ratio test. The reviewer independently reran the frozen source with `--ignore-signs` on 2026-12-03 at 17:35:13 UTC. The process exited 0 in 2.149 seconds and reproduced the 84 cycle orientations, 96 five-vertex orientations, and 96 negative-ratio obstructions. Source SHA-256 `c5e8942f1a09b83f567e684f812cf4bc5dfa2bc9ce862852f4f440a99b0f3c04` and stdout SHA-256 `17b88676946c80dfc3db4baf0a954c54de91c605603545ba4496a0637a795a5e` are bound in `../reviews/function-field-independent-receipt.json`.
