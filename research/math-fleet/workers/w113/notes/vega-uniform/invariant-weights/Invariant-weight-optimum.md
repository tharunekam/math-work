# Sharp sparse-half energy for every automorphism-invariant weighting of Vega13

Let \(m(w)\) be the minimum of \(\sum_{\{i,j\}\in E}s_i s_j\) over all real selectors with \(0\leq s_i\leq w_i\) and \(\sum_i s_i=1/2\). Use the original thirteen-vertex graph from the registered adjacency guard. The eight automorphisms have four vertex orbits:
\[
 A=\{0,3,11,12\},\quad B=\{1,2,7,10\},\quad C=\{4\},\quad D=\{5,6,8,9\}.
\]
Write \(a,b,c,d\) for the respective weights **per vertex**. The invariant weightings are therefore the entire tetrahedron \(a,b,c,d\geq0,\ 4a+4b+c+4d=1\).

The maximum of \(m(w)\) on this tetrahedron is exactly \(3/160\), a gap of \(1/800\) below \(1/50\). The full set of maximizers is the single line segment
\[
 (a,b,c,d)=\left(\frac t{10},\frac{1-t}{10},\frac1{10},\frac18\right),
 \qquad 0\leq t\leq\frac{\sqrt{29}-5}{4}.
\]
Every positive parameter in this interval gives strictly positive weights on all thirteen vertices. The halves minimized over here are arbitrary and need not be invariant.

## Upper bound on the full tetrahedron

For an original mask \(F\) and vertex \(p\notin F\), a policy takes all the available weights on \(F\), takes \(1/2-w(F)\) at \(p\), and zero elsewhere. It is feasible when \(0\leq1/2-w(F)\leq w_p\). Its cost is a quadratic in the four weights. An independent mask of mass at least one half also gives a zero-cost half.

Two particular policies suffice around every equality point. The policy \(F=368,p=9\) has cost \(P=d(1/2-c-2d)\). The policy \(F=428,p=10\) has cost \(Q=d(1/2-a-b-2d)\). Their joint feasibility requires \(0\leq1/2-c-3d\leq d\) and \(0\leq1/2-a-2b-2d\leq b\). On that region,
\[
 m(w)\leq\min(P,Q)\leq(P+4Q)/5
 =\frac{3}{160}-\frac65(d-1/8)^2 .
\]
Equality requires \(d=1/8\) and \(P=Q\), hence \(c=a+b=1/10\).

The attached binary subdivision covers the full tetrahedron. Each split bisects one edge and replaces its endpoints in turn. The two child tetrahedra cover their parent, including the common face. The checker reconstructs all vertices from the four normalized basis weights and checks the following decisions in exact integer arithmetic.

| Leaf argument | Count | Verification |
| --- | ---: | --- |
| The two policies \(P,Q\) | 530 | Both policies are feasible at every vertex. Their bounds are affine, hence they hold on the tetrahedron. |
| An independent half | 7 | The same original independent mask has mass at least \(1/2\) at all four vertices. |
| A strict single-policy bound | 1,713 | The original selector is feasible at all four vertices. All ten diagonal and mixed coefficients of its quadratic energy are strictly below \(3/160\). |
| A strict bound from the centroid | 667 | An original policy at the centroid has cost \(E\). The checker verifies \(E+R/2<3/160\), where \(R\) is the greatest total variation distance from the centroid to the four vertices. |

For the third row, if \(s_i\) are the four vertex selectors, the selector at barycentric coordinates \(\lambda_i\) is \(\sum_i\lambda_i s_i\). Its energy is a convex combination, with coefficients \(\lambda_i\lambda_j\), of the ten polarized energies. For the fourth row, any change in the ambient weighting by total variation \(r\) requires removing at most \(r\) from an existing half. Adding that mass back raises unordered energy by at most \(r/2\), since the total final mass is \(1/2\) and deleting mass does not increase energy. Total variation from a fixed center is convex. These arguments apply to boundary weights and closed tetrahedra.

There are 2,916 binary splits, 2,917 terminal tetrahedra and 17,130 exact strict polarized comparisons. The maximum subdivision depth is 28. Thus every equality point lies in a two-policy region and satisfies the line equations above.

## The exact minimum on the full candidate line

Allow the parameter on the indicated line to range over its full feasible interval \(0\leq t\leq1\). Put \(\theta=(\sqrt{29}-5)/4\). The table gives the exact value of \(1600\,m(w(t))\).

| Interval | Exact numerator | One minimizing original mask and pivot |
| --- | --- | --- |
| \(0\leq t\leq\theta\) | \(30\) | \(3396,\ 1\) |
| \(\theta\leq t\leq1/4\) | \(34-40t-16t^2\) | \(3417,\ 1\) |
| \(1/4\leq t\leq1/2\) | \(26-8t-16t^2\) | \(3416,\ 0\) |
| \(1/2\leq t\leq1\) | \(26-16t\) | \(3408,\ 0\) |

For completeness, a minimum over real halves is always attained by an original full-set-and-pivot policy. Starting from any minimum with two coordinates strictly between their bounds, transfer mass between them while keeping their sum fixed. The cost along the feasible segment is affine for nonadjacent coordinates and concave for adjacent ones. One endpoint costs no more. Iteration gives at most one interior coordinate. If all coordinates are at bounds, the same selector has a policy representation by taking a residual of zero or the whole pivot weight.

The checker forms all 53,248 masks and pivots, intersects both affine feasibility inequalities with the closed parameter interval, and computes the cost polynomial from all 28 original edges. It checks every feasible competitor against the claimed polynomial at both interval endpoints, and at an interior quadratic minimum when present. Signs at \(\theta\) are computed in \(\mathbb Q(\sqrt{29})\) by integer comparison. The line has 26,338 nonempty policy domains and requires 65,292 interval comparisons. The second piece leaves the constant value precisely when \(4t^2+10t-1\) becomes positive. Every subsequent value is strictly smaller. This proves the full equality characterization.

## A rising direction at the degree-twelve weighting

With \(q=(1,3,3,1,3,4,4,3,4,4,3,1,1)\), take the separate invariant segment
\[
 w(t)=(2q+t(-2,1,1,-2,4,0,0,1,0,0,1,-2,-2))/70,\qquad 0\leq t\leq1.
\]
Its exact minimum is \(\min(88+8t,104-32t)/4900\). The same endpoint proof tests 12,624 feasible domains with 22,870 comparisons. The witnesses are \(3396,1\) and \(848,5\). This gives strict ascent from \(m(q/35)=22/1225\), with a peak of \(114/6125\) at \(t=2/5\).

## Reproduction

Run the adjacent `check_invariant_weights.mjs` with Node. The checker reads and authenticates the original Lean graph guard, independently constructs all automorphisms, verifies the subdivision against physical vertex masks, and reproduces both exact envelopes and the recorded verdict. The enclosing theorem assumes invariance of the original weighting under all eight automorphisms.
