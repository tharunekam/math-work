# Sharp triangle cost for regular graphs at mass near one half

Let \(I=[6249/12500,6251/12500]\), \(v=5(q-1/2)\), and
\[
 K_{\rm reg}(q)=\frac54\left(\frac32-|v|\right)
                   \frac{1-4v^2/5}{1-v^2}.
\]
For finite graphs in which every physical vertex has degree \(2n/5\), this is the sharp first-order coefficient of the unordered triangle density \(T=\#K_3(G)/n^3\) in the upper bound for \(\beta_q-(q/5-2/25)\). The assertion is uniform for \(q\in I\). More generally the same sequential upper bound holds if the maximum deviation of the normalized degrees from a common number tends to zero and the graph has mean one-third shortfall below the absolute constant in the [unrestricted sharp theorem](Sharp-triangle-supersaturation-mass.md). The extremizing examples have exact degree \(2n/5\) and can be made even-order. At \(q=1/2\) the coefficient is \(15/8\); for other \(q\in I\) it is strictly smaller than the unrestricted coefficient \(25q^2(4/5-q)\).

## How regularity restricts a physical neighbour vector

We use the marked-vertex proof and notation of the unrestricted theorem. Along a sequence approaching the upper envelope, the cut limit is a balanced complete five-cycle. Its average degree is \(2/5\), so near regularity gives \(d(v)/n=2/5+o(1)\) uniformly. The rescaled five coordinates \(y_j=5z_j\) of every neighbour vector therefore sum to \(2+o(1)\). Clipping and adjusting this total gives coordinates in \([0,1]\) of sum exactly two, with uniform \(o(1)\) error. These errors concern \(O(T)\) marked mass. Low-low triangle cost has coefficient \(1+u+o(1)<K_{\rm reg}(q)\), with \(u=5q-2\). The sharp claim follows if the tangent comparison
\[
 \frac{2-u}{25}
  -\frac1{50}\sum_{i,d}(1-y_i-y_{i+d}-u y_{i+2d})_+
 \ \le\ \frac{K_{\rm reg}(q)}{25}\sum_i y_i y_{i+2}
\]
holds for all five-vectors in this slice. Indices are modulo five and \(d\) ranges over the two signs.

Outside the boxes around the uniform and five complete-neighbour vectors, the [same exact interval subdivision](triangle-supersaturation-mass-replay.json) verifies the stronger midpoint margin \(1/12\) in the normalization \(\Psi=(4/5)G_{1/2}\): 18,543 boxes were visited and every leaf was discharged. Varying \(u\) costs at most \(0.03\) in \(G\). Replacing \(K(q)\) by \(K_{\rm reg}(q)\) costs at most \(0.03\) there, since \(K(q)<1.876\), \(K_{\rm reg}(q)\ge1.8745\), \(E(y)=\sum_i y_i y_{i+2}\le\sum_i y_i=2\), and the multiplier of the change is \(10E(y)\). The central margin \(5/48>0.06\) absorbs both losses. In the five complete-neighbour boxes repeat the physical fixed-colour bound with \(K_{\rm reg}\): every inward coefficient still exceeds \(3.6\), and the quadratic error is at most \(19/8\) times the one-norm of the displacement. Thus only the box \(7/20\le y_j\le9/20\) remains.

## A four-dimensional quadratic minimum on both parameter intervals

Write \(\ell_{i,d}x=x_i+x_{i+d}+u x_{i+2d}\). For \(\sum x_j=0\) and \(\ell_{i,d}x\ge-1\) for all ten rows, the exact minimum is
\[
 \min E(x)=-\frac5{5-w^2},\qquad w=2v,\qquad |w|\le1/1250.
\]
A single attaining vector is
\[
 x=\frac{(2w,-5-3w,2w,5-3w,2w)}{5-w^2}.
\]
The verifier also checks its zero sum, all ten slacks, and the attaining identity as polynomials. [Symbolic integer certificate](verify_regular_triangle_tangent.mjs) · [Exact replay](regular-triangle-tangent-replay.json).

For completeness the polytope is bounded: the sum of the ten rows is zero, so every row lies in \([-1,9]\); their linear map is injective because the difference of a row and the reverse row compares \((1-u)(x_i-x_{i+2d})\). Minimize on a face of least dimension. Stationarity on the affine hull holds, and a singular restricted Hessian would permit a constant-value displacement to its boundary. Hence it suffices to select up to four additional independent active rows beside the zero-sum equation and solve the resulting linear Lagrange system. This covers vertices too, where the affine equations alone determine the point.

The matrix coefficients are polynomials in \(w\). A determinant term has degree at most twice the number of active inequalities: each active row is linear once as a constraint and once as a multiplier column. The verifier recovers these integer polynomials by exact difference interpolation of fraction-free determinants and checks an extra value. For each nonsingular system it either rules out a defining inequality or proves \((5-w^2)E(x)+5\ge0\) after multiplying by the square of the determinant. On each punctured side of zero its sign checks compare the first nonzero coefficient with the sum of the absolute higher coefficients at radius \(1/1250\). These polynomial comparisons cover both *entire* parameter intervals. Of 386 face systems, 702 sides were nonsingular, 580 were infeasible, 82 had strictly positive slack and 40 attained zero. The bound at \(w=0\) follows by continuity: any feasible zero-parameter vector can first be shrunk toward the origin to give all inequalities strict and then approached from either side; the stated witness also attains at zero.

### The complete nonuniform equality locus

For \(w\ne0\) the minimizing vectors \(x\) form exactly ten closed line segments arranged in a cycle. To label the ten dihedral images of the displayed vector, use rotations \(i=0,\ldots,4\), and within each rotation list the direction \(+1\) then \(-1\); image \(2i+\mathbf1_{\{d=-1\}}\) at coordinate \(j\) uses witness coordinate \(i+dj\). The verifier compares every nonsingular stationary zero to this list by exact rational-function identities. It also checks that \(E(x^a-x^b)=0\) for exactly the adjacent pairs in the cycle
\[
           0,3,2,1,4,9,6,7,8,5,0
\]
and that \(E(x^a-x^b)<0\) for every other pair on both parameter sides.

To account for every singular minimizer, take its minimal polytope face. If its restricted Hessian has a null vector, stationarity makes both displacements along that vector preserve the minimum up to the two boundary faces. The original point is a convex combination of those two boundary minima. Induction on dimension expresses every minimum as a convex combination of the ten registered stationary points. For coefficients \(\lambda_a\) the energy of such a combination equals \(m-\sum_{a<b}\lambda_a\lambda_bE(x^a-x^b)\). With the pair signs just verified, equality requires all pairs in the support to be adjacent. The cycle has no three-clique, proving the claim. In particular, for fixed \(q\ne1/2\), every limiting marked neighbour profile contributing at the sharp regular slope lies on the translated and scaled decagon \(y=(2/5){\bf1}+(2v/5)x\): the parameter-box and hinge-slack estimates are strict off it, apart from the excluded complete-neighbour vectors.

## Paying for violated inequalities

At \(v=0\) the unrestricted \(15/8\) bound already applies. Otherwise write \(y_j=2/5+(2v/5)x_j\), so \(\sum x_j=0\). Set \(H=\sum_{i,d}(-1-\ell_{i,d}x)_+\) and \(s=\max_{i,d}(-1-\ell_{i,d}x)_+\). Multiplying the physical excess by 25 gives precisely
\[
          A-\tfrac15|v|H,\qquad A=\tfrac32-|v|,
 \qquad E(y)=\tfrac45+\tfrac4{25}v^2 E(x).
\]
For \(v<0\) the hinge simplification uses \(\sum_{i,d}\ell_{i,d}x=0\). Let \(m=-5/(5-4v^2)\). The exact minimum above proves \(E(x)\ge m(1+s)^2\), since \(x/(1+s)\) is feasible. The proposed coefficient is \(K_{\rm reg}=A/(4/5+4v^2m/25)\). The extra possible quadratic loss is absorbed by the explicit hinge cost because
\[
 K_{\rm reg}\tfrac4{25}|m|\,|v|(2+s)<1/5 .
\]
Indeed \(|v|s\le(5/2)(2+u)\|y-(2/5){\bf1}\|_\infty<0.313\) in this box, \(|v|\le1/2500\), \(K_{\rm reg}<1.876\), and \(|m|<1.001\). This proves the physical inequality. At the exact witness all hinges vanish in \(H\) and \(E(x)=m\), giving equality. The marked-vertex and triangle-count summation now gives the upper bound for the original graph. Strict separation from \(K(q)\) for fixed \(q\ne1/2\) also follows from the unrestricted tangent certificate: its sole positive-triangle equality vector is \(y_j=1/(2+u)\), which has total different from two.

## Exactly regular physical sharp examples

Take five equally weighted complete five-cycle base classes of total mass \(1-e\). Let \(Y=(2/5){\bf1}+(2v/5)x\) with the displayed extremal vector (at \(v=0\) put \(Y_j=2/5\)). Give an exceptional mass \(e\) ten rotation/reflection types of equal weight, with cross densities to the base given by the ten dihedral images of \(Y\). These numbers lie in \([0,1]\); their sum is two. Every type sees exactly \(2/5\) of the base, and each base class sees \(2/5\) in the exceptional distribution. A regular internal exceptional graphon of degree fraction \(2/5\) makes the entire graphon \(2/5\)-regular. Its internal energy changes each candidate by at most \(O(e^2)\).

For fixed captured fractions on the exceptional types, minimize over the base. The base cost is a positive multiple of the cycle energy plus a linear form. A mass shift in two fractional base coordinates remains concave, so there is a minimizing configuration with only one possibly fractional coordinate. The selected base fraction lies strictly between \(2/5\) and \(3/5\). Of these endpoints only the ten nominal types can minimize when \(e\) is small: two full adjacent classes or a pivot seeing both full classes incur a fixed positive gap at \(e=0\), uniformly in \(q\in I\). Within a nominal type the change in the pivot to restore total mass has marginal \(1/5+O(e)\). Optimizing each captured exceptional fraction at first order consequently gives exactly the hinge functional in the left side of the physical inequality times \(e\), with \(O(e^2)\) error. Dihedral averaging of exceptional types makes this the same on all ten nominal selectors. The unordered triangle count is \(eE(Y)/25+O(e^2)\). As the hinge inequality is an equality for \(Y\), the ratio tends to \(K_{\rm reg}(q)\).

For a deterministic finite implementation, approximate \(Y\) by rational coordinates in the box of the same exact sum two, then use \(a\) equal-size physical types in each base colour, with \(a\) divisible by their denominators. At each exceptional orientation include every tuple selecting exactly \(aY_j\) of the \(a\) types in class \(j\). Take five copies of each tuple and join exceptional copies in the complete balanced five-cycle pattern on their copy labels. The orientation populations are equal because the product of the five binomial counts is invariant under permutation. Every exceptional vertex sees \(2/5\) both in the base (fixed row sum) and in the exceptional population (the copy labels); each base vertex sees \(2/5\) in the exceptional population by dihedral averaging. Rational twin blow-ups thus have exactly \(2n/5\) neighbours at every vertex. As in the [deterministic half example](Sharp-triangle-supersaturation.md), sampling without replacement bounds the difference in cross energy uniformly over every selector by \(e/\sqrt{20a}\). The exceptional internal block contributes \(O(e^2)\); one-exceptional triangles have the stated density by their prescribed class counts. Let the rounding error in \(Y\) tend to zero, \(a\to\infty\) and \(e\downarrow0\). Even common multiples of clone counts can make the integer floor-size discrepancy \(o(e)\). This proves physical sharpness.
