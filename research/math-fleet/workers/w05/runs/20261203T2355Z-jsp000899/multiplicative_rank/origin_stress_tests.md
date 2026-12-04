# Which origin could control multiplicative rank?

Let \(S=\{\zeta^j:0\le j<n\}\) be the vertices of a regular \(n\)-gon. It has exactly \(\lfloor n/2\rfloor\) distances and no collinear triple. Its multiplicative rank about its circumcenter is zero.

About a generic origin the same set has full coordinate rank. Fix a number \(t\) transcendental over \(\overline{\mathbb Q}\). If \(\prod_j(t-\zeta^j)^{a_j}=1\) with integer exponents, transcendence gives an identity of rational functions \(T\). Taking the order at \(T=\zeta^j\) forces \(a_j=0\) for every \(j\). The unscaled coordinates therefore have rank \(n\); relative to any one coordinate, their ratios have rank \(n-1\), independent of a common similarity scale.

Restricting the origin to a data site also fails as a test of small rank at the sharp bound. For an odd prime \(p\) use a vertex of a regular \(p\)-gon as origin. By rotation it may be taken to be 1. The nonzero site displacements, scaled by the adjacent displacement, include
\[
 \eta_a=(1-\zeta^a)/(1-\zeta),\qquad 2\le a\le (p-1)/2 .
\]
For prime conductor these \((p-3)/2\) circular units are multiplicatively independent modulo roots of unity. Thus even the group of ratios, invariant under common scaling, has at least that rank. The ratio of the corresponding squared distances is \(\eta_a\overline{\eta_a}=\zeta^{1-a}\eta_a^2\); the relative squared-length palette likewise has rank at least \((p-3)/2\). [Bulant, *On Washington group of circular units*, Section 2, p. 41](https://www.dml.cz/bitstream/handle/10338.dmlcz/133268/MathSlov_55-2005-1_4.pdf)

A uniform statement that assigns small rank to every origin, each site anchor or the actual squared-length palette would thus fail for extremizers. These examples have low rank at their geometric circumcenter. They do not contradict a result selecting a distinguished origin for a strict counterexample. The logarithmic lower bound in proof.md means an unspecified \(O(\log n)\) upper bound would still be compatible: one would need a smaller growth order or a quantitatively stronger constant. The affine angular field in direction_field.md is invariant under common scaling and translation, and is not subject to the fixed-origin ambiguity. Generating that field by rotations does not bound its multiplicative rank.
