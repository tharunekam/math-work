# Two independently oriented squares

**Exact restricted result.** Let A={0,1,i,1+i} in the complex plane. If the set P=A+tA has sixteen distinct sites and no three collinear, its minimum possible number of positive squared distances, over all complex t, is **13**. It is achieved at t=(√15−5+i(3−√15))/4. This family consists of Minkowski sums of two square vertex sets of arbitrary scale and relative rotation. The points need not lie in a common planar lattice or on a single circle. This minimum is greater than the seven distances required of a 16-site counterexample to Erdős 1082(i). Other arrangements remain open. No priority or Lean-verification claim is made.

## Why the continuous parameter search is finite

A formal nonzero difference in P is u+tv with u=a+ib and v=c+id, each coordinate in {−1,0,1}. Every such difference is realized by some pair of index tuples. Its squared length is the product of

\[
 (a^2+b^2,\;2(ac+bd),\;2(bc-ad),\;c^2+d^2)
 \quad\hbox{with}\quad (1,x,y,R),\qquad R=x^2+y^2,
\]

where t=x+iy and the product denotes a dot product. There are twenty distinct coefficient vectors. Equal lengths impose homogeneous linear equations on this four-coordinate vector. After normalizing sign and integer content there are 113 different collision equations.

With no collisions there are twenty values. If the collision equations at a parameter span just one rational direction h, two profiles agree exactly when they have the same exterior product with h. The minimum across these 113 possible one-dimensional subspaces is fourteen. For rank at least two choose any two independent collision directions h,k and form W=span(h,k). There are 3,586 such subspaces. Exterior products h∧k are normalized to avoid repeated work. Distinct profiles at generic points of the corresponding affine line in (x,y,R)-space are counted by v↦h∧k∧v. Equality of images is equivalent to their difference lying in W.

For no three collinear, also consider every ordered pair of differences corresponding to a triple of sites. If the differences are u+tv and w+tz, its oriented area is proportional to the dot product with the profile

\[
(\det(u,w),\;\det(u,z)+\det(v,w),\;u\cdot z-v\cdot w,\;\det(v,z)).
\]

There are 47 distinct area conditions after normalization. A subspace W containing one of them can be discarded because every parameter on that line then has a collinear triple. An identity between two sites also makes such a determinant zero. The triples here refer to index tuples before taking their images.

The intersection of independent affine planes is empty or a rational affine line. Substitute its rational parameterization in R=x²+y². A vertical line in the R direction has one rational intersection. Otherwise this gives a nonconstant quadratic polynomial with positive quadratic coefficient. A negative discriminant gives no realization. A nonnegative rational square gives rational points, for which the program directly evaluates every length and all 47 area constraints. A positive nonsquare yields two quadratic conjugate points. A rational affine-linear form can vanish at either irrational point only if it vanishes identically on the line, since the vanishing of a nonconstant rational linear form would fix the parameter to a rational value. Therefore the quotient-class count gives the exact number of lengths at both points, and the area check for the subspace suffices.

Each parameter with collision rank at least two occurs on a line examined this way, including the special rational parameters of rank three. The computation leaves 96 rational parameters in general position, with a minimum of sixteen lengths. The minimum over admissible irrational quadratic parameters is thirteen. Eight different rational lines give this minimum. These lower bounds combined with the rank-zero and rank-one counts yield the result without assuming a separate lattice theorem.

## Witness and replay

The sixteen explicit sites, after multiplying coordinates by four, are

\[
 (4a-5c-3d+(c+d)\sqrt{15},\enspace 4b+3c-5d+(-c+d)\sqrt{15}),
 \qquad a,b,c,d\in\{0,1\}.
\]

A separate verification evaluates all 120 squared distances and all 560 triangle determinants in Z[√15]. It finds thirteen distinct positive values and no zero determinant. The coefficients for the actual squared distances, as well as the complete counts across the rank strata, are recorded in `mixed_square_templates.jsonl`. Replay with `python research/theory/mixed_square_templates.py`.

## Other templates

For any fixed finite list of Gaussian-rational pairs (a_j,b_j), the same method applies to points a_j+t b_j. In particular, if the collision rank is three then the parameter is Gaussian rational. For rank at most one, every parameter of a nondegenerate configuration can be approached by Gaussian rationals retaining its existing distance coincidences: for one nontrivial equation |A+Bt|=|C+Dt| use the parameterization t=(vC−A)/(B−vD), where v varies over rational points of the unit circle. When the two affine complex functions are proportional, either the equation is an identity or its solution is their common rational zero. Degenerate constant cases are handled directly. The ordinary no-collinearity and distinctness requirements are open conditions and persist under sufficiently close perturbation. Additional coincidences cannot undo a prospective upper bound on the number of distances. Hence Wu and Peng's theorem for Gaussian-rational sites would exclude a counterexample on these ranks for every fixed template. Rank two leaves the finitely many rational or quadratic intersections described above. The explicit sixteen-site computation uses direct ranks and determinants to obtain the sharper bound for its fixed square template.
