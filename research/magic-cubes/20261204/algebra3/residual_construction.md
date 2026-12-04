# Geometric residual-point construction on the positive 3367 seed

The two established root rows are (2,9,33) and (15,16,34). To obtain any further rational row, with no height restriction, write its center as $9/t$ and its two outer roots as $9r/t$ and $9s/t$. The following complete intersection contains exactly the possible third rows at rational $t\ne0$.

$$ r^3=1-\frac{721}{729}t^3,\qquad s^3=1+\frac{35208}{729}t^3. $$

The branch point B=(1,1,0) is rational, and the two original rows give Q=(2/9,33/9,1) and U=(15/16,34/16,9/16). There is no rational point over $t=\infty$, since the leading coordinate ratio would require the cube root of −721/729. The smooth projective curve is the genus-ten complete intersection of two diagonal cubics in projective three-space. It has degree 9.

For each degree $d=1,2,3$, take all rational hypersurface sections uniquely forced by imposing contact of arbitrary nonnegative orders at B,Q,U. Only their restrictions to the curve matter. A basis of this space of homogeneous sections in the chart with homogenizing variable 1 consists of the monomials $r^i s^j t^k$ with $0\le i,j<3$ and $i+j+k\le d$. The two defining cubics reduce all other terms and give dimensions 4, 10 and 18. The divisor of a nonzero restriction has degree $9d$, so it suffices to enumerate triples of orders with sum at most $9d$. At each of the three points, t minus its known value is a local parameter because r and s are nonzero. Their local power series are obtained from the exact rational binomial series for the two cube roots. The vanishing of each Taylor coefficient is a rational linear constraint. Every one-dimensional resulting section space is retained once, up to multiplication by a scalar. Once a fixed space has dimension one, increasing a contact order can only preserve that unique section or annihilate it.

For each retained section f one computes the norm of f down to the t-line by successively taking its two polynomial resultants against the defining cubics. Every possible new rational point gives a rational root of this nonzero norm, of degree at most $9d$. An exact rational-root calculation followed by the two signed rational cube-root tests distinguishes true rational points from projections of conjugate points. All 10, 55 and 171 uniquely forced sections yield only the parameter values 0, 1 and 9/16.

A second calculation also permits arbitrary contact along any one of four rational quadratic divisors above $t=0$. Besides B the fiber has four Galois-conjugate pairs represented by $(\omega^a,\omega^b,0)$ for $(a,b)=(0,1),(1,0),(1,1),(1,2)$. For rational sections, vanishing to order h at either member gives two rational coefficient conditions per jet, obtained in the basis $1,\omega$. The sum of the imposed orders at the three rational points plus twice the quadratic-pair order is bounded by $9d$. Within each degree, duplicate sections from different pairs were counted once.

| Section degree | Distinct forced sections | Nonbaseline rational roots summed over sections | New rational columns |
|---:|---:|---:|---:|
| 1 | 23 | 4 | 0 |
| 2 | 335 | 8 | 0 |
| 3 | 1894 | 12 | 0 |

This construction tests intersections with individual rational sections defined by the indicated incidence conditions; it does not classify every rational section in the higher-dimensional remaining pencils. The computations have no bound on the heights of residual rational roots. The complete scripts and transcripts are osculating_sections.gp/.txt and branch_residuals.gp/.txt.

## Dual rational point generators

The map from the Fermat difference curve $A^3-B^3=d$ to the weighted Mordell curve is $(A,B)\mapsto(4c^2AB,4c^3(A^3+B^3))$ with $c=6/35929$, $d=4222483867$. It sends the Fermat identity at infinity to the Mordell identity, and, being a nonconstant morphism between elliptic curves, is an isogeny. Its inverse on rational image points is obtained by taking the two unique rational cube roots of $(Y\pm4D)/(8c^3)$. The six basis points of the full descent kernel therefore yield a full group basis of the direct Fermat difference curve. Geometrically the kernel has order three; its two nonidentity geometric points at infinity are not rational. Each of the six rational preimages and its exact pushforward are verified in dual_fermat_basis.py/.txt.

A final implementation simultaneously allows all seven markings (three rational points and the four rational quadratic pairs), with independent contact orders. Exact linear restriction branches only when the dimension drops, since a contained subspace of unchanged dimension is the same subspace. For nonzero sections the sum of prescribed orders, weighted by conjugate-orbit size, cannot exceed $9d$. The complete counts at degrees 1, 2 and 3 are respectively 23, 742 and 10,057 distinct sections. Across all their exact norm polynomials, the only rational parameters beyond 0,1,9/16 were −9/2, −9/34, −3/5 and −3/11. None gave a rational point on the complete intersection. Thus no marked osculating chord, quadric or cubic of this kind gives a new rational row. See all_branch_residuals.gp and all_branch_residuals.txt.
