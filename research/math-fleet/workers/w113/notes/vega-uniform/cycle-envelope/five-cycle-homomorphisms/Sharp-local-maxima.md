# Two algebraic constraints on a sharp triangle-free sparse half

Let \(G\) be a finite simple triangle-free graph, let \(T\) be a nonempty vertex support, and give the vertices of \(T\) strictly positive real capacities \(w_i\) of total one. Write \(m(w)\) for the minimum unordered edge cost of a selector \(0\le s_i\le w_i\), \(\sum s_i=1/2\). All neighborhoods and edges below are those of the induced graph on \(T\). The relative interior of its probability simplex has dimension \(d=|T|-1\).

**Theorem.** At every relative local maximum with \(m(w)=1/50\), the normalized coordinates of \(w\) satisfy two coprime polynomials over \(\mathbb Q\), each of degree at most two. The loci of all such local maxima have real semialgebraic dimension at most \(d-2\). Equivalently, the normalized coordinate field has transcendence degree at most \(d-2\) over \(\mathbb Q\). The finite list of equations is determined by the graph. This statement applies to every triangle-free graph independently of the sparse-half conjecture.

In particular, if the weak bound \(m\le1/50\) holds throughout the face, every equality weighting on that face is a local maximum and satisfies the conclusion. For Vega this reduces the possible sharp loci even on the six remaining positive templates. It does not classify these loci or exclude isolated positive equality points.

## Endpoint policies

With two fractional coordinates of a half selector, move mass between them with opposite signs. Its cost along the available interval is concave, since the quadratic coefficient is minus their edge indicator. An endpoint of this interval has no higher cost and fewer fractional coordinates. Repeating gives a minimizing endpoint with full set \(S\), pivot \(p\notin S\), and selected pivot mass \(r=1/2-\sum_{i\in S}w_i\). When there is no fractional coordinate, choose any unselected pivot with \(r=0\). At least one unselected vertex exists in that case.

Put \(A=S\cap N(p)\), \(B=S\setminus A\) and \(\gamma=w(A)\). The cost polynomial on the normalized hyperplane is
\[
 q_{S,p}=E_S(w)+(1/2-w(S))\gamma .
\]
Its feasibility requires \(0\le r\le w_p\). Its only feasibility walls are subset-sum hyperplanes \(w(U)=1/2\). Off these walls, exactly the same finite list of policies is feasible throughout some neighborhood of \(w\).

## A single cost polynomial cannot give this local maximum

Work in the normalized chart that eliminates \(w_p\). All \(w_i\) for \(i\in S\) are free to vary in a neighborhood, since the support weights are positive. The set \(A\) is independent by triangle-freeness. In these coordinates the polynomial is
\[
 q_{S,p}=\tfrac12\gamma-\gamma^2
   +\sum_{\{i,j\}\in E(B)} w_iw_j
   -\sum_{\substack{i\in A,\ j\in B\\ i j\notin E}}w_iw_j .
\]
At a local maximum its Hessian must be negative semidefinite. Every \(B\)-diagonal entry is zero, so its entire row must be zero: the determinant of its two-by-two principal minor with another index is the negative of the square of their off-diagonal entry. Thus \(B\) is independent and every \(A,B\) pair is an edge. The polynomial reduces to \(\gamma(1/2-\gamma)\). When \(A\) is empty it vanishes. When \(A\) is nonempty, stationarity forces \(\gamma=1/4\), giving \(1/16\). Neither alternative gives \(1/50\).

Consequently, away from every feasibility wall, at least two **distinct cost polynomials** must attain \(1/50\) at a local maximum of that value. If there were only one, all other feasible polynomials would have positive slack in a neighborhood and \(m\) would equal that polynomial throughout a neighborhood. This argument permits different policies to define identical polynomials.

## Why the two equations are independent

For every nonconstant endpoint polynomial, \(q_{S,p}-1/50\) is an irreducible quadratic over \(\mathbb Q\) in normalized coordinates. If \(A\ne\varnothing\), keep a single coordinate \(x\) of \(A\) and set every other free coordinate to zero, with normalization enforced by \(w_p\). The restriction is \(-x^2+x/2-1/50\), with discriminant \(17/100\), a nonsquare in \(\mathbb Q\). A rational product of two affine polynomials would give a factorization of this degree-two restriction. If \(A=\varnothing\), nonconstancy supplies an edge of \(S\). Keeping just its two coordinates yields \(xy-1/50\), also irreducible. These algebraic restrictions need not be feasible halves.

On a feasibility wall use \(w(U)-1/2\) and one active \(q_{S,p}-1/50\). The latter has positive value before subtraction, so is nonconstant, and its irreducibility makes the two polynomials coprime.

Off the walls choose two distinct active polynomials \(q,q'\). The positive-support graph is nonbipartite: in a bipartite graph the heavier color class supplies an independent half. The two selected-neighbor sets \(A,A'\) are independent and therefore cannot cover this whole graph. At the probability vertex \(e_v\) for some \(v\) outside their union, \(q(e_v)=q'(e_v)=0\). If \(q-1/50\) and \(q'-1/50\) were proportional, this evaluation would make their scalar of proportionality one, contrary to their distinctness. Irreducibility now gives coprimality.

For clarity about dimension, use a common rational affine chart on the normalized simplex. Its coordinate polynomial ring is a unique factorization domain. The kernel of evaluation at any such \(w\) is a prime ideal containing the two coprime polynomials. Every height-one prime is generated by one irreducible polynomial, so this prime has height at least two. The dimension formula for a polynomial ring gives the stated transcendence-degree bound. The same argument at the minimal primes containing each pair bounds the dimension of their common algebraic zero locus by \(d-2\); only finitely many pairs arise. These common zero loci and the polynomial inequalities specifying local maxima are semialgebraic.

## Original six-template sizes

The counts below identify polynomials after normalization, including permanently equivalent policies only once. In each column, zero costs are omitted. For the full 13-vertex graph there are 53,248 endpoint descriptions and 39,362 distinct nonconstant cost polynomials. The local-maximum theorem also applies without generating this catalog.

| Original support mask | Dimension | Nonconstant polynomials | Nonempty selected-neighbor set | Empty selected-neighbor set | Upper dimension at a sharp local maximum |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2037 | 8 | 1,612 | 1,529 | 83 | 6 |
| 2039 | 9 | 3,598 | 3,446 | 152 | 7 |
| 2047 | 10 | 7,904 | 7,623 | 281 | 8 |
| 4087 | 10 | 8,059 | 7,773 | 286 | 8 |
| 4095 | 11 | 17,762 | 17,228 | 534 | 9 |
| 8191 | 12 | 39,362 | 38,397 | 965 | 10 |

The integer checker homogenizes each cost to degree two by replacing \(1/2\) by \(\sum w_i/2\). Homogeneous quadratic polynomials agreeing on the normalized positive simplex agree everywhere by scaling. It compares all diagonal and mixed coefficients to count identical cost polynomials. A selected neighbor is detected by its nonzero diagonal coefficient, so the last two count categories are intrinsic to the polynomial.
