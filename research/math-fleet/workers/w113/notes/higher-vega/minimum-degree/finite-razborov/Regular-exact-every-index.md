# The exact sparse half at every regular Vega index

Let \(i\ge3\), \(a=3i-2\), and let \(c,p\in\{0,1\}\) indicate deletion of ground vertex \(2i-1\) and of the odd pole. Use the integral regular weighting described below. The results concern real half selectors on the labeled physical vertices with the **unordered** edge cost \(\sum_{\{u,v\}\in E}s_us_v\), and arbitrary real occupancies \(0\le s\le w\) of total \(K/2\). The normalized optimum divides the following raw cost by \(K^2\).

| \(c\) | \(p\) | raw total \(K\) | exact raw minimum |
|--:|--:|--:|--:|
| 0 | 0 | \(9a-1\) | \(a(3a-1)/2\) |
| 0 | 1 | \(9a-4\) | \((3a^2-4a+2)/2\) |
| 1 | 0 | \(9a-4\) | \(3a(a-1)/2\) |
| 1 | 1 | \(9a-7\) | \(3(a-1)^2/2\) |

At \(i=2\) the four exact raw optima in this order are \(22,17,17,15\). For \(i\ge3\), the four differences \(K^2-54Q_{\min}\) are respectively \(9a+1,36a-38,9a+16,36a-32\). In particular the convergence is strictly from below, and for each fixed pair of deletion flags the normalized optimum increases with \(i\) on \(i\ge3\) (differentiate these linear-over-square gaps). Thus all four normalized sequences have common supremum \(1/54\), approached from below. The exact all-index theorem uses the physical ground graph and all six ground-coordinate orders. No symmetry of the two deletion flags or equality of the three finite ground blocks is assumed.

## Original graph and attaining selectors

Number the ground \(0,\ldots,3i-2\). Increasing labels \(u<v\) are adjacent if \(i\le v-u\le2i-1\). Divide the ground consecutively into \(A,B,C\) of lengths \(i,i,i-1\). Each ring vertex \(j\in\mathbf Z/6\) sees all of group \(j\bmod3\), its two cyclic neighbors and its parity pole. The poles see each other. Ground capacities are 3 except that \(w(0)=1+c,\ w(i-1)=3-c,\ w(2i-1)=1-c\). In ring order they are
\[
(a,a-p-c,a-1,a-p,a-c,a-1-p),
\]
and on the even and odd poles they are \(1+p,1-p\). Zero sites can be discarded. The three ground totals are exactly \(a,a-c,a-1\). The sum is \(K=9a-1-3(c+p)\) and each positive physical site has neighbor mass \(3a-c-p\). These identities can also be checked by summing the indicated ring and interval neighbors of each vertex.

Take all of \(A\) and ring vertices \(1,2,4\), together with \((a+1-p+c)/2\) units at ring 5. It is feasible for \(i\ge3\). The two contributing edges are \(1\!-\!2\) and \(4\!-\!5\). This yields
\[
(a-p-c)(a-1)+(a-c)(a+1-p+c)/2.
\]
The task is to bound *every* real half from below by this value.

## Why this includes every positive regular weighting of the host

Fix a common weighted degree and write the unknown ground weights as \(A_j,B_j,C_j\). All rows within a fixed group have the same ring neighbors. Consequently equal degrees of consecutive \(A\)-rows give \(B_j=C_j\) for \(0\le j\le i-2\). Consecutive surviving \(B\)-rows give \(C_j=A_{j+1}\) for \(0\le j\le i-2-c\), and consecutive \(C\)-rows give \(A_{j+1}=B_{j+1}\) for \(0\le j\le i-3\). Empty ranges cause no restriction at index two. All the ordinary ground sites therefore have one common weight \(u\). Two remaining ground variables suffice, namely \(A_0\) and \(B_{i-1}\) if \(c=0\), or \(A_0\) and \(A_{i-1}\) if \(c=1\).

Use physical representatives \(A_0,B_0,C_0\), all six ring rows and every surviving pole row. These give a square system in \(11-p\) unknowns in the order \(u,A_0,\text{other exceptional ground site},H_0,\ldots,H_5,P_0[,P_1]\). The first three rows see respectively every \(B\), \(A_0\) and every \(C\), and \(B_0\) and every \(A\) except \(A_0\). Each ring row sees its entire corresponding block. Thus, as \(i\) increases by one, only the \(u\) column changes; it increases by one in the first nine rows and is constant on the pole rows. The determinant is therefore affine in \(i\). Direct integer determinants at \(i=2,3\) in the displayed order of deletion flags are \((12,21),(11,20),(-11,-20),(-10,-19)\). Hence
\[
\det M_{i,c,p}=(-1)^c(9i-6-c-p)\ne0 .
\]
The positive regular vector already displayed has common degree \(9i-6-c-p\). Invertibility proves that every other regular vector on *the same positive support* is a scalar multiple. Normalization fixes that scalar. This characterizes all normalized strictly positive regular weightings on each of the four physical hosts. It does not assert uniqueness for arbitrary induced subgraphs.

Run `python3 check_regular_rigidity.py` for the physical two-point determinant calculation in all four cases and direct matrix reconstructions through index 63. The determinant conclusion for all indices follows from the column formula above.

The displayed integral vector is primitive. If the even/odd poles both survive, it has a pole of weight 1; if the ground deletion is absent, it has a ground site of weight 1. In the remaining double-deletion case it has surviving sites of weights 2 and 3. Thus every positive-integer regular complete blow-up is an integer multiple of this vector. If its order \(n=kK\) is even, the exact raw least edge count in an \(n/2\)-vertex induced subgraph is \(k^2\) times the table entry. Indeed the exhibited selector has integral coordinates after multiplication by \(k\), since its pivot is the residual of an integer half mass after the other full sites. At index two the same integrality follows by minimizing at a box endpoint with one pivot. On an odd-order regular blow-up with \(i\\ge3\), use a floor half by removing half a unit at the attaining ring-5 pivot. This gives the explicit upper bound \(k^2Q_{\\min}-k(a-c)/2\) for its induced undirected edge count. The all-real theorem above supplies equality at true half mass.

### Integral degree vectors and finite order

Let \(A\) be the full physical adjacency matrix, \(w\) the primitive integral regular capacity vector, and \(d=3a-c-p=(K+1)/3\). Replace each group of consecutive ground degree rows by its first row and all successive differences. This integral row operation has determinant one. The \(3i-4-c\) difference rows equate ordinary ground coordinates. Their pairs are connected, by the explicit chains above, on \(3i-3-c\) ordinary coordinates, so they are signed edge equations of a tree. Choose one root coordinate \(u\) and change the remaining ordinary coordinates to their differences from their parents. Reconstructing the original coordinates along the tree proves this change is unimodular. Removing these unit pivots leaves the displayed compressed matrix. Hence \(\lvert\det A\rvert=d\).

Symmetry and \(Aw=d\mathbf 1\) give \(w\cdot(Ax)\equiv0\pmod d\) for integer \(x\). Primitivity makes this congruence kernel an index-\(d\) lattice in \(\mathbb Z^V\), the same index as the integer image of \(A\). Consequently
\[
 A\mathbb Z^V=\{b\in\mathbb Z^V:w\cdot b\equiv0\pmod d\}.
\]
The Smith normal form is \(\mathrm{diag}(1,\ldots,1,d)\). Integer solvability here permits signed coordinates. Nonnegativity requires the additional coordinate inequalities on the unique inverse solution.

Suppose a finite graph \(G\) has a surjective homomorphism onto the full physical host. Let \(x\) be its fiber counts, and \(n=\sum x\). Each actual vertex in fiber \(v\) has degree at most \((Ax)_v\). Thus \(\delta(G)\le\lfloor dn/K\rfloor\). If \(\delta(G)>n/3\), put \(\rho=3(\lfloor n/3\rfloor+1)-n\). All rows satisfy \(3(Ax)_v-n\ge\rho\) and \(w\cdot(3Ax-n\mathbf 1)=(3d-K)n=n\). Consequently \(n\ge\rho K\). Equality forces every host degree tight, so uniqueness gives \(x=\rho w\). Every actual vertex then meets its own capacity for available neighbors, forcing every edge between host-adjacent fibers. Equality characterizes the complete \(\rho\)-fold regular blow-up.

## Two independent ground inequalities

Write \(x,y,z\) for the raw selected ground masses, local labels starting at zero in each group. The ground edge relations are
\[
 A_jB_k:\ j\le k,\qquad B_jC_k:\ j\le k,\qquad C_jA_k:\ j<k.
\]
Every triple of one vertex from each group has at least one edge. If \(xyz>0\), average the triple assertion with the three normalized selected weight distributions to obtain
\(Q_{AB}/(xy)+Q_{BC}/(yz)+Q_{CA}/(zx)\ge1\). For zero block totals the same lower bound below follows from nonnegativity. Thus
\[
 Q_{\rm core}\ge\min(xy,yz,zx).
\]

In the same cyclic order put \(L=(a+2-c,a-c,a+c)\) and \(h_g=x_g+x_{g+1}-L_g\). A second physical bound is
\[
 Q_{\rm core}\ \ge\ \tfrac12\sum_g(h_g)_+\bigl((h_g)_++3\bigr).
\]
For a matched pair with selections \(u,v\le3\), use \(uv=3(u+v-3)+(3-u)(3-v)\). For the \(AB\) diagonal \(A_jB_{j+\ell}\), \(1\le\ell<i\), the unmatched \(A\)-tail has capacity at most \(3\ell-c\), the unmatched \(B\)-head has capacity \(3\ell\), and there are \(i-\ell\) matched pairs. Their total contribution is at least \(3(h_{AB}-3\ell)\). On the main diagonal, when \(c=1\), the last pair has capacities \(2,0\), and its product of deficits from 3 contributes at least 3. This gives the same bound for \(\ell=0\). When \(c=0\) the uncorrected identity suffices. For \(BC\) use \(B_jC_{j+\ell}\); the unmatched \(B\)-tail has capacity \(3\ell+1-c\), the unmatched \(C\)-head has capacity \(3\ell\), and there are \(i-1-\ell\) pairs. For \(CA\) use \(C_jA_{j+1+\ell}\); the unmatched \(C\)-tail is \(3\ell\), the unmatched \(A\)-head is \(1+c+3\ell\), and the count is \(i-1-\ell\). Both cases give the respective bound \(3(h_g-3\ell)\). Independently all diagonal costs are nonnegative. The ground block capacities imply that the positive terms stop before the diagonals run out. Finally, for \(h=3k+r\ge0\), \(0\le r<3\), the difference
\[
3\sum_{\ell\ge0}(h-3\ell)_+-h(h+3)/2=r(3-r)/2
\]
is nonnegative. This proves the second estimate.

## Reduction to a four-dimensional polynomial certificate

Global weighted regularity gives \(Q(w-s)=Q(s)\) at mass \(K/2\), by expanding both edge sums and using \(\sum_i s_i\,\deg_w(i)=(K/2)(3a-c-p)\). Use the complement if needed so the selected ground total is at most half its capacity. Keep the selected ground weights fixed. The remaining objective on the ring/poles is separately affine, with nonpositive second derivative on every mass-preserving coordinate-pair line (the only quadratic term on such a line is \(-u^2\) when the coordinates are adjacent). Consecutively moving to the lower-cost endpoint yields six ring and two pole coordinates comprising a set of full sites, a pivot, and all others zero. Zero and full pivot residuals are allowed. Consequently it suffices to check all choices of that full set and pivot.

Normalize all masses by \(a\), and let \(t=1/a\). Below \(x,y,z\) refer to the normalized ground totals in their original \(A,B,C\) order. The ground capacities are \(1,1-ct,1-t\) and \(2(x+y+z)\le3-(c+1)t\). For the exterior mask \(M\) and pivot \(k\) let \(H\) be its forced vector. The full entries are their capacities divided by \(a\); the pivot equals \((9-(1+3(c+p))t)/2-x-y-z-\sum_{j\in M} H_j\). Require it between zero and its capacity. Append the ground order \(0\le x_{\sigma(0)}\le x_{\sigma(1)}\le x_{\sigma(2)}\). These are linear constraints in \(x,y,z,t\). We certify every point with \(0<t\le1/13\); boundary points at \(t=0\) in a positive-\(t\) cell are included.

Put \(e=(2-c,-c,c)\), \(h_j=x_j+x_{j+1}-1-e_jt\). The normalized exterior cost is
\[
 Q_{\rm out}=H_6H_7+\sum_{j=0}^{5}H_j(H_{j+1\bmod6}+x_{j\bmod3}+H_{6+(j\bmod2)}).
\]
Let \(D=Q_{\rm out}-(1-(p+c)t)(1-t)-(1-ct)(1+(1-p+c)t)/2\) be the difference from the proposed total before the core is added. On each cell the admissible total differences have two lower bounds
\[
 A=D+x_{\sigma(0)}x_{\sigma(1)},\qquad
 B=D+\tfrac12\sum_{g\in I}h_g(h_g+3t),
\]
where \(I\) contains every pair for which \(h_g+3t\ge0\) at all vertices of the current cell. This is valid even where \(h_g<0\), since the included polynomial there is nonpositive, and omitted positive-part terms are nonnegative. Each polynomial is quadratic in the four variables. The checker finds a single \(\theta\in[0,1]\) per certified convex cell so that *every* polarized coefficient of \((1-\theta)A+\theta B\) on the full list of vertices is nonnegative. For convex combinations the resulting quadratic is the nonnegative weighted double sum of these coefficients. All constraints on \(\theta\) are checked by exact integer cross multiplication.

## Verification and coverage

Run `node verify-regular-all.mjs` and compare the JSON to `regular-all-indices-certified.json`. No package installation is required. The code uses integer homogeneous coordinates. The row vector \((X,Y,Z,T,D)\), \(D>0\), represents \((X,Y,Z,T)/D\). On a pair of such rows the checker evaluates the two polynomials by integral homogeneous polarization. Determinants, endpoint clipping and edge-selection distances are separated from the sign decisions. Every intermediate in the small 3-by-3 determinant/clip system is an integer within the exact range of JavaScript Number; the source checks the coefficient bounds before enumeration. All polynomial signs, mixed controls, rational mixing parameters, dimension tests, and midpoint coordinates use BigInt. A float distance chooses which edge to bisect; either child decomposition is an exact midpoint subdivision for every choice of edge.

Every vertex has three linearly independent active spatial normals, since otherwise it could be moved in both directions with \(t\) fixed. Solve their three equations by Cramer's rule to obtain a line affine in \(t\), then intersect that line with all inequalities including \(0\le t\le1/13\); a vertex occurs at an interval endpoint. A failed initial whole-polytope test is followed by pulling triangulation over its genuine facets. Each facet comes from an original defining halfspace. This construction recursively takes the cone from its first vertex to the facets missing that vertex, identifying repeated facets and testing their exact affine dimensions. If a simplex still needs subdivision, the two pieces from bisecting one edge cover it. Each numerical inequality that ultimately establishes a lower bound is checked exactly on the resulting closed cells.

All 24 combinations of the deletion flags and the six orders were exhausted. There are 11,184 nonempty positive-\(t\) exterior/order cells; 19,344 final convex pieces, 6,468 midpoint subdivisions, and 1,048,248 nonnegative-mixing coefficient constraints on accepted pieces. Maximum bisection depth is 7. This covers **every** \(i\ge5\) since \(3\cdot5-2=13\). The remaining indices \(i=2,3,4\) use a second source, `verify-regular-small.mjs`, which constructs each physical adjacency row and enumerates the original vertices of the half-mass box. For each full-site mask it adds either the unique zero-residual vector or each unfilled site admitting a strict pivot. The mask total and its integer induced cost use a one-vertex recurrence, and the pivot contributes its selection times the full neighbor mass. Multiplying by two keeps all these costs integral. Completeness is the same concave pair-rounding argument now applied to all physical coordinates. Across 12 separate graphs it checks 1,345,536 full masks and 1,716,394 distinct feasible endpoint vectors. Run `node verify-regular-small.mjs` and compare `regular-small-physical.json`. These two independent exact verifiers suffice for the entire table, including the exceptional index two. An earlier independent finite triple computation through index 25 is preserved at W113 `1b8138fc6eabc635061457be21da0f04493d0b92`.
