# Rigidity through every orthogonal quadratic-product value

Let \(U\subseteq\mathbb R^3\) be connected and open. Let \(C:U\to\operatorname{Sym}^3(\mathbb R^3)\) be \(C^2\), with the Euclidean identification of a symmetric scalar cubic and its symmetric bilinear vector-valued tensor. Suppose JD Jones's midpoint quartic vanishes throughout \(U\),
\[
 Q_C(DC)(v)=0,\qquad
 Q_C(J)(v)=2C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v)).
\]

If, at one point of \(U\), the scalar cubic has the form
\[
 3z(ax^2+by^2),\qquad ab\ne0,
\]
in some orthonormal coordinates, then \(C\) is constant on \(U\).

The result concerns a single attained tensor value. Neighboring tensor values range over the full ten-dimensional space of cubics. It uses the quartic developed in JD Jones's Euclidean midpoint-rigidity source. [Original jet development](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79)

## Normalization and the first-jet matrix

Orthogonal coordinate changes preserve all contractions in \(Q\). Multiplying a whole field by a nonzero constant multiplies its quartic by the square of that constant. We may therefore set
\[
 C_{002}=1,\qquad C_{112}=t=b/a,\qquad t\ne0,
\]
with every remaining coefficient zero up to symmetry.

There are thirty first-jet coordinates \(J_{\ell,ijk}\), with \(0\le\ell<3\) and \(0\le i\le j\le k<3\). Expand each component of \(Q_C(J)(v)\) in the degree-four input monomials. The resulting matrix has forty-four nonzero rows and thirty columns, and every entry is linear in \(t\).

The attached verifier reconstructs this matrix directly from the three contractions defining \(Q\). It records two genuine thirty-by-thirty minors. The primitive greatest common divisor of their determinant polynomials is
\[
 t^6(t-1)^3(t+1)^4.                                      \tag{1}
\]
In particular, the first determinant is
\[
 170993385472000\,t^6(t-1)^3(t+1)^4
 (15t^4-394t^3+1002t^2-714t+115).
\]
The second determinant and both row lists are supplied as exact integer data in the receipt. Each polynomial is reconstructed from its values at the thirty-one integers \(0,\ldots,30\). The determinant degree is at most thirty because every matrix entry is linear. Exact interpolation therefore determines the determinant identically. A further evaluation at \(31\) is also checked.

Equation (1) proves that \(Q_C\) has rank thirty for every real \(t\notin\{0,-1,1\}\). One of these full-rank minors remains nonzero in a neighborhood of each such tensor in the full ten-dimensional space of cubic values. Hence every solution has zero derivative wherever it takes values in that neighborhood.

## The circular case \(t=1\)

At \(t=1\), an exact twenty-nine-by-twenty-nine coefficient minor is
\[
 -6061057848115200.
\]
A generator \(K\) of the kernel has the following nonzero coordinates.

| Derivative coordinate | Cubic coordinate | \(K\) |
| --- | --- | ---: |
| \(0\) | \(000\) | \(-24\) |
| \(0\) | \(011\) | \(-8\) |
| \(0\) | \(022\) | \(3\) |
| \(1\) | \(001\) | \(-8\) |
| \(1\) | \(111\) | \(-24\) |
| \(1\) | \(122\) | \(3\) |
| \(2\) | \(002\) | \(12\) |
| \(2\) | \(112\) | \(12\) |
| \(2\) | \(222\) | \(6\) |

The verifier checks every quartic coefficient of \(Q_C(K)=0\). The nonzero minor and this vector establish rank twenty-nine and a one-dimensional kernel over the reals.

Put \(e_z=(0,0,1)\). The \(z\)-component of \(Q_C(A)(e_z)\) is zero for every first jet \(A\). Indeed, \(C(e_z,e_z)=0\) and \(C(e_z,\cdot)\) has image in the \(xy\)-plane. In contrast, exact substitution gives
\[
 Q_{K_{e_z}}(K)(e_z)=108e_z.                              \tag{2}
\]

These facts force derivative vanishing in a neighborhood of the circular tensor value. To prove this, suppose there were tensor values \(C_i\to C\) attained by solutions with nonzero first jets. Normalize those first jets to \(J_i\) of norm one and pass to a subsequence \(J_i\to J\). The identity \(Q_{C_i}(J_i)=0\) yields \(J=\alpha K\) with \(\alpha\ne0\).

The nonzero twenty-nine-minor gives \(\operatorname{rank}Q_{C_i}\ge29\) for all large \(i\). The nonzero kernel gives the reverse bound, so all these image spaces have dimension twenty-nine. Their limiting subspace is \(\operatorname{im}Q_C\). Differentiating the field equation in direction \(w\) gives
\[
 Q_{C_i}(D_wDC_i)+Q_{(DC_i)_w}(DC_i)=0.
\]
After division by the squared first-jet norm, this implies
\(Q_{(J_i)_w}(J_i)\in\operatorname{im}Q_{C_i}\). Passing to the limit gives
\(Q_{J_w}(J)\in\operatorname{im}Q_C\). With \(w=e_z\), equation (2) contradicts the vanishing \(z\)-component of that image at \(e_z\).

The argument uses the \(C^2\) regularity needed to differentiate the quartic.

## The split case \(t=-1\)

The orthogonal change
\[
 u=(x+y)/\sqrt2,\qquad v=(x-y)/\sqrt2
\]
turns \(3z(x^2-y^2)\) into \(6uvz\). This is the orthogonal ternary-product value treated in the earlier exact second-jet theorem. Its first-jet kernel has dimension two. For every nonzero kernel vector, the three differentiated quartics span at least two dimensions modulo the original image, while nearby images with a nonzero kernel can gain at most one dimension. The resulting contradiction gives the same neighborhood derivative-vanishing conclusion. The earlier proof includes both kernel vectors and an exact nonzero determinant of five quadratic-minor coefficient rows. [Orthogonal ternary-product theorem and certificate](https://github.com/tharunekam/math-work/blob/6ef512b44b310047271854cc4a1e746e190d7a22/research/math-fleet/workers/w100/second-jet/OrthogonalTernaryProduct.md)

## Connectedness and scope

Let \(C_0\) be the attained quadratic-product value. In every case above, some neighborhood of \(C_0\) forces derivative vanishing. The level set \(\{p\in U:C(p)=C_0\}\) is nonempty and relatively closed. At any of its points, continuity places the field in the derivative-vanishing neighborhood on a small ball. The field is constant on that ball, so the level set is also open. Connectedness gives \(C\equiv C_0\).

For example, the scalar cubic
\[
 2(x^3+y^3+z^3-3xyz)
\]
is an orthogonal circular value. If \(u=(x+y+z)/\sqrt3\), with orthogonal transverse coordinates \(r,s\), its factorization becomes \(3\sqrt3\,u(r^2+s^2)\).

The proof and exact arithmetic certificate cover all real nonzero \(a,b\), with unrestricted signs and ratios. They establish a mathematical theorem. Lean formalization of the full neighborhood argument remains pending.

Run the attached \`verify-orthogonal-quadratic-product.js\` with Node.js to regenerate \`orthogonal-quadratic-product-verification.json\`.
