# Unrestricted quartic injectivity on coordinate orbits of cubic forms

For a real symmetric cubic \(c\) on a Euclidean space \(E\), form the linear map on the **whole** first-jet space \(E^*\otimes\operatorname{Sym}^3E^*\),
\[
 \mathcal O_c(J)(u)=2c(u,J_u(u,u))+5J_{c(u,u)}(u,u)-4J_u(u,c(u,u)).
\]
Call \(c\) injective when this map has zero kernel. Matrix entries are polynomial in the coefficients of \(c\). Thus injectivity is an open real algebraic rank condition. If a \(C^1\) field solves the quartic equation and takes an injective value, that value's fiber is open and closed in the connected domain. In fact at every point in a small neighborhood the derivative must vanish.

Let \(h\) be an essential cubic, meaning that its symmetric product has zero common radical. The following statements apply separately to ordinary real cubics in \(n\) variables and the real parts of complex cubics in \(n\) variables.

* If \(n\ge3\) and the complex projective hypersurface of \(h\) has a smooth point with nondegenerate second fundamental form, a generic change of coordinates makes the cubic injective. In particular every smooth complex projective cubic has this property.
* If \(h\) is reducible over the complex numbers, a generic change of coordinates makes the cubic injective in every dimension \(n\ge2\).
* Every essential binary or ternary cubic has this property, including all singular cubics.

For an ordinary real cubic the coordinate changes range over \(\mathrm{GL}_n(\mathbb R)\). For the real part of a holomorphic cubic they range over \(\mathrm{GL}_n(\mathbb C)\), acting on the complex arguments before taking the real part. In each case the good matrices form a nonempty real Zariski-open subset of the indicated group and are Euclidean dense. The Euclidean metric in the quartic equation remains fixed throughout. The conclusion is generic on each orbit. An individual Euclidean representative may have a kernel.

## Two models in arbitrary dimension

Use coordinates \(z,y,x_1,\ldots,x_m\). The verified full-space injective models are
\[
 h_m=z^2 y+z\sum_{i=1}^m x_i^2,\qquad
 g_m=z\left((y+z)^2+\sum_{i=1}^m x_i^2\right).
\]
For ordinary real forms, \(h_m\) is covered for \(m\ge1\) and \(g_m\) for \(m\ge0\). For the real parts of these complex forms both are covered for \(m\ge0\). Scaling an entire cubic by a nonzero real number preserves its rank. The real \(h_0=z^2y\) genuinely has a first-jet kernel, while its oblique representative \(g_0\) is injective.

Each subspace \(U\) obtained by retaining \(z,y\) and a subset of the \(x_i\) is closed under the cubic product. In the holomorphic case retain both real coordinates of each complex label. Self-adjointness gives \(c(u,U^\perp)\subset U^\perp\) for \(u\in U\). Projecting the value of \(\mathcal O_c(J)(u)\) onto \(U\) thus gives exactly the quartic of the restriction of the four lowered jet slots to \(U\). Every component of \(J\) uses at most four \(x_i\) labels. Once injectivity is proved for \(m\le4\) in the stated ranges it follows in every larger dimension by retaining a four-label subset containing the labels of the component.

For \(m\le4\), reflections \(x_i\mapsto-x_i\) preserve the model, including both real coordinates for a complex label. Each jet component belongs to the character with the odd-occurrence set among its four slots. Equivariance makes the kernel a direct sum of its intersections with these character spaces. Coordinate permutations preserve the cubic and identify characters of the same cardinality. It suffices to check the character of each initial segment of labels.

The accompanying verifier constructs the full real trilinear tensor in each case. For the real part model it uses
\(\operatorname{Re}(i^k h_{abc})\) when \(k\) of the three lowered slots are imaginary coordinates. A column consists of a symmetric cubic basis tensor \(b\) with derivative coordinate \(l\). For \(f=c(u,u)\), its evaluation is
\[
 u_l\big(2c(u,b(u,u))-4b(u,f)\big)+5f_l b(u,u).
\]
The evaluations use fixed integer points reduced modulo \(1009\). Row elimination yields a square minor for each character. A nonzero residue proves that the integer determinant is nonzero. The 59 nonzero minors cover all four model families, with each dimension and exact row-selection rule recorded. Their sizes range up to \(608\) rows and columns. For instance, at \(m=4\) the holomorphic \(h_m\) sector sizes are \(608,400,264,128,64\), with determinant residues \(57,986,871,588,928\). For the ordinary real \(h_4\) the corresponding sizes are \(52,32,20,8,4\), with residues \(129,604,173,52,316\). [Standalone verifier](verify-cubic-orbit-injectivity.mjs) · [Exact determinant receipts](cubic-orbit-injectivity-verification.json)

## A smooth nonparabolic point

At a smooth complex projective point \(p\) choose homogeneous coordinates with \(p=[1:0:\cdots:0]\) in the \(z\)-slot and tangent hyperplane \(y=0\). The \(z^3\) term of \(h\) is zero. The \(z^2\)-linear part can be taken to be \(z^2y\). In the term \(zq(x,y)\), restriction to \(y=0\) is the second fundamental form on the tangents modulo the point. By hypothesis this is nonsingular. Choose complex \(x\)-coordinates so the restriction is \(\sum x_i^2\).

Give \(z,x_i,y\) weights \(2,1,0\). The entire highest weight, four, is exactly \(h_{n-2}\). Substituting \(t^2z,tx,y\) and dividing the polynomial by \(t^4\) makes it converge coefficientwise to this model as \(t\) tends to infinity. The scalar normalization preserves rank, or can be realized by another uniform rescaling of a cubic's arguments.

For an ordinary real cubic the coordinate changes used to reach the model can be complex. The jet matrix has a complexification with ordinary bilinear Euclidean contractions. At the model its integer minor is nonzero. Composing this minor with the complex coordinate change on the original real cubic gives a polynomial in the entries of the change matrix, with real coefficients, which is nonzero somewhere over \(\mathbb C\). Since invertible real matrices are Zariski dense, the minor is nonzero for a nonempty real Zariski-open subset of \(\mathrm{GL}_n(\mathbb R)\).

In the holomorphic case the initial complex coordinate change is an allowed real change on \(\mathbb C^n\). Taking the degeneration parameter positive real preserves the coefficientwise limit after taking real parts. This gives a nonzero minor at some genuine complex coordinate change. Its coefficients are polynomials in the real and imaginary entries of the change matrix, proving the claimed real algebraic openness.

For a smooth projective cubic the quadrics given by its partial derivatives have no common base point. The polar map is a morphism whose pullback of \(\mathcal O(1)\) is the ample \(\mathcal O(2)\), so it cannot contract a complete curve. Its restriction to the hypersurface, the Gauss map, is therefore finite onto its image. In characteristic zero it has injective differential at general smooth points. The differential of the Gauss map in tangent directions is exactly the second fundamental form. [Huybrechts, The Geometry of Cubic Hypersurfaces, discussion of the Gauss map](https://www.math.uni-bonn.de/people/huybrech/Notes.pdf)

## Linear times quadratic and the low-dimensional cases

Write a complex-factorable cubic as \(LQ\) with \(L\) linear. Essentiality implies that the quadratic has rank at least \(n-1\). A vector in the radical of \(Q\) and in \(\ker L\) would otherwise annihilate the cubic. If \(Q\) has full rank and \(n\ge3\), its smooth quadric has nondegenerate second fundamental form. Choose a point outside the component \(L=0\). The product has the same local hypersurface there, so the preceding argument applies. If \(Q\) has rank \(n-1\), \(L\) is nonzero on its one-dimensional radical. Take \(z=L\) and coordinates on the complementary \(\ker L\), where \(Q\) is nonsingular. Over \(\mathbb C\) one obtains \(z(y^2+\sum x_i^2)\). The shear \(y\mapsto y+z\) gives the certified model \(g_{n-2}\). The same real-density or real-part arguments as above transmit its nonzero minor.

Every essential complex binary cubic either has three distinct roots or a double root and a distinct simple root. The ordinary real representatives \(x^3+y^3\) and \(x^3+3x^2y\) have unrestricted \(8\)-dimensional jet minors \(176\) and \(276\) modulo \(1009\). These two forms represent the two complex projective orbits. For holomorphic real parts the double-root case is \(g_0\). Three distinct roots give a representative \(x^3+y^3\), the orthogonal sum of two harmonic complex lines. Its unrestricted injectivity is given by the direct-sum certificate. [Mixed orthogonal cubic blocks](MixedCubicBlockRigidity.md)

A nonlinear irreducible complex projective plane curve in characteristic zero has nonconstant Gauss map on its smooth locus. A constant tangent line would contain every smooth point and hence the curve. The map of curves is separable, so at a general smooth point its differential is nonzero. This supplies the nonparabolic point required above for irreducible ternary cubics. Reducible cubics were already covered. As independent numerical controls, one common set of 56 points gives \(336\)-by-\(336\) unrestricted real minors for five expressly singular ternary real-part examples. For \(6xyz,\ x^3+3y^2z,\ x^3+y^3+6xyz,\ 3x^2z+3xy^2,\ x^3+3xy^2+3xz^2\) the residues are respectively \(804,414,926,247,497\).

These statements identify Euclidean representatives with trivial first-jet kernel, and prove actual local and global constancy for quartic fields taking any such representative. They leave open individual representatives on the exceptional algebraic rank locus. The fourth-order identity comes from JD Jones's work on the Euclidean dual-midpoint conjecture of Frank Nielsen and Kazuki Okamura. The general proof and exact arithmetic fixture await Lean formalization. [Nielsen and Okamura, Conjecture 9.1](https://arxiv.org/abs/2609.07551)
