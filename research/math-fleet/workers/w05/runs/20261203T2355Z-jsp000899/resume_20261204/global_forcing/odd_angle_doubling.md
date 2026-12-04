# A doubled-angle redrawing forces a circle for 924 sites

Write δ(u)=u/conj(u) for the doubled direction of a nonzero complex displacement. Suppose two labeled real planar configurations (z_i),(w_i) each have distinct sites with no three collinear. Suppose there is a common complex phase λ of modulus one and signs ε_ij in {−1,1} such that

    δ(w_i−w_j) = λ ε_ij δ(z_i−z_j)².

If the signs give a monochromatic clique of seven sites, all original sites lie on a single circle, possibly with its center added. Consequently this conclusion holds for n≥924. In the totally positive unit case of the original global-distance problem this proves the required half bound for n≥924 in every degree and conductor.

## Four sites of one sign

Translations and independent complex similarities of the two configurations preserve the displayed form and adjust only the common phase. Within a monochromatic four-clique send the same two sites to 0 and 1 in both lists. Evaluation on that edge makes the coefficient λε on all six edges equal to 1. For a third site z=x+iy with partner w, the two anchor equations say

    w=c z²,        w−1=d(z−1)²

for nonzero real c,d. Both y and Im(w) are nonzero by the two general-position assumptions. Taking imaginary parts gives cx=d(x−1), hence x is neither 0 nor 1. Eliminating d from the real parts gives c=(x−1)/D_z where D_z=|z|²−x, in particular D_z≠0. Now take the fourth site v=u+it, with mate w_v. The same formula applies. The remaining edge says Im((w−w_v)conj(z−v)²)=0. Direct expansion after multiplying by D_z D_v gives

    2(xt−uy)((x−1)t−(u−1)y)(tD_z−yD_v)=0.

The first two factors are nonzero by general position at 0 and 1. Thus D_z/y=D_v/t. The circumcenter of the triangle 0,1,z is 1/2+iD_z/(2y), so all four original sites are concyclic.

Also, no triangle of one sign has a right angle. Indeed the quotient of two incident perpendicular original directions is −1; squaring eliminates the sign, so their images would be parallel and the image triangle collinear.

## The image of a monochromatic circle

For a monochromatic clique of at least four, fix a triple. The four-site result puts every other member of the clique on its circumcircle. Normalize this original circle to the unit circle. The clique contains no antipodes since the angle they subtend at any third member is right. For distinct nonantipodal unit points a,b one has δ(a−b)=−ab and δ(a²−b²)=−a²b². The squared sites a² are therefore distinct on the unit circle, and their pairwise directions differ from the partners' directions by one common phase. After a rotation of the partners all corresponding joining segments of these two lists are parallel. A real scaling and translation then maps the first two partner sites to the desired squares; the nonparallel joining lines from their two squares uniquely determine the image of every other partner. We have arranged w_a=a² throughout the clique. Its normalized edge coefficient is −1, and every edge in the entire configuration has normalized coefficient ±1.

Consider an original site z outside the unit circle in the sense |z|≠1, with partner w. At most two clique members give coefficient −1 to this site, because three would make a monochromatic four-clique, and their circumcircle excludes z. For any clique member a giving coefficient +1, clearing the nonzero edge denominators and using conj(a)=1/a gives

    F(a)=(w−a²)(a conj(z)−1)²−(a² conj(w)−1)(z−a)²=0.

This polynomial in a has degree at most four. If it vanishes identically, evaluation at a=z gives (w−z²)(|z|²−1)²=0, hence w=z². With this substitution the polynomial is exactly

    2(z−a)(a conj(z)−1)(a² conj(z)−z).

An identically zero product requires z=0, and then w=0. Every off-circle noncentral site can consequently see at most four clique members of coefficient +1 and at most two of coefficient −1. Seven clique members exclude every such site.

The standard elementary Ramsey recurrence R(r,s)≤R(r−1,s)+R(r,s−1), with R(1,s)=R(r,1)=1, gives R(7,7)≤binom(12,6)=924. This proves the announced geometric conclusion. A circle with or without its center attains the required lower bound by the reflection argument in [the dyadic descent note](parallel_perpendicular_descent.md).

## Application to unit squared distances

Assume the squared lengths after a common rescaling are totally positive algebraic units in a totally real number field. The [CM unit criterion](cm_unit_directions.md) gives the global half bound, or after an edge normalization puts all sites and their unit pair differences in a cyclotomic field with all δ(u) roots of unity there. By [dyadic descent](parallel_perpendicular_descent.md) a failing configuration of n≥18 would have all these properties in C=Q(ζ_t) for t odd. The automorphism σ of C defined by σ(ζ_t)=ζ_t² commutes with complex conjugation. It preserves distinctness and all nonzero triangle signed areas, so the sites w_i=σ(z_i) are again in general position. Writing each δ(u)=eξ with e=±1 and ξ of odd order dividing t shows σ(δ(u))=eδ(u)². Thus the geometric statement applies and precludes n≥924 in the failing case. The argument does not decide the intermediate cardinalities for general CM-unit data or arbitrary real palettes.
