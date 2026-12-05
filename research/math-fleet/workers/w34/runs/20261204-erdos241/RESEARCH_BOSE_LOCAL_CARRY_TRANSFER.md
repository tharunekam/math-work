# Local integer densities in a compressed Bose--Chowla construction

Worker w34, Erdos 241. This is a written consequence of the two estimates (1) and (2) in the mixed-character manuscript, Git blob 58d4b0b4fdfdf980085e06b4e6f58337443ead34. That manuscript proves the finite-field estimates and its modular corollary. Here the retained elements need only form a B3 set of integers when represented by their least residues. All estimates concern the single construction specified below. The general extremal interval problem remains open.

Let q tend to infinity along odd prime powers. For each q choose a generator of the multiplicative group of the degree-three extension, a degree-three element theta with monic minimal polynomial m, and M=(q^3-1)/2. Put
$$
 a(x)=[\log(\theta-x)]_M\in\{0,\ldots,M-1\},\qquad h(x)=a(x)/M
 \quad(x\in\mathbf F_q).
$$
The a(x) are distinct because theta-x=±(theta-y) is impossible at x≠y. Select U among the labels so that the integers a(U) have unique size-three multiset sums. Write p_* for the unique root on [0,1] of
$$
 33p^3-37p^2+15p-3=0.
$$
For every fixed interval J in [0,1] of width w,
$$
 \limsup_{q\to\infty}q^{-1}\#\{x\in U:h(x)\in J\}\le p_* w.                 \tag{1}
$$
In particular p_* is between 0.627867 and 0.627868. If the ambient integer interval has endpoints converging after division by M and width N/M tending to w>0, the same conclusion gives
$$
 \limsup \frac{|a(U)\cap J_q|^3}{N}\le 2p_*^3 w^2 <0.495035 w^2.       \tag{2}
$$
Endpoint inclusions have no effect. Macroscopic intervals may vary by a convergent subsequence or an endpoint sandwich. No uniform small-scale limit is asserted for w tending to zero.

## Empirical measure and integer carries

Let T be the uniform ordered sextuple law for f+g=2m, with f and g monic cubics having roots x_1,x_2,x_3 and y_1,y_2,y_3, respectively. No root can appear on both sides since such a root would be an element of the base field annihilating m. The sum of the three x heights equals the sum of the three y heights modulo 1. Both claims hold for every sextuple, including triples containing a repeated root.

Katz's line estimate for degree three bounds each fixed nonprincipal height Fourier sum on the entire label set by 2 sqrt(q), for large q. Thus all-label height probability tends weakly to Lebesgue measure. From any subsequence take a further one on which the kept subprobability converges weakly. Its limit has density r with 0≤r≤1 by domination; deletion has density 1-r. Write l(u)=1 on [0,1] for the uncolored density, extending l and both colored densities by zero outside.

For arbitrary prescribed colors (kept, deleted, uncolored) on x_1,x_2,x_3,y_1, let their limiting densities be r_1,r_2,r_3,r_4 in {r,l-r,l}. For those records in T the unnormalized joint limiting measure of the five heights (u_1,...,u_5) of x_1,x_2,x_3,y_1,y_2 is
$$
      \prod_{i=1}^4 r_i(u_i)\,du_1\cdots du_5\quad\text{on }[0,1]^5.  \tag{3}
$$
Indeed test each of the first four empirical marks by its color times an arbitrary continuous periodic function of height. A nonzero Fourier mode in the fifth coordinate vanishes by mixed-character estimate (2). Its zero mode factors by estimate (1). Finite sums of such product tests determine the weak limit on the five-torus. All limiting coordinate-cut and affine carry hyperplanes have zero measure by domination by the five-dimensional Lebesgue measure. Consequently one can use ordinary representatives in [0,1), interval restrictions, and the last coordinate
$$
 u_6=\{S-u_4-u_5\},\qquad S=u_1+u_2+u_3.
$$
Permuting slots on either side or exchanging the two triples gives each corresponding version of (3). Conditional independence of two *arbitrary* color marks on the response side is not used.

## A direct convolution inequality

Fix J and set H=1_J, R=r1_J and D=H-R. Put ordinary real-line convolution powers in parentheses below. For a triple of kept x labels in J, the indicator of a zero-carry response with all y in J is bounded above by the sum of its three indicators with a specified response deleted: a completely kept zero-carry response would contradict integer B3 and the disjointness of the two triples. Integrate this finite inequality after multiplying by any bounded nonnegative continuous function of the x heights. In the limit, for R(u_1)R(u_2)R(u_3)du_1du_2du_3-a.e. triple it gives
$$
       H^{*3}(S)\le 3(D*H*H)(S).
$$
The fifth-coordinate integral with sixth coordinate equal to the real S-u_4-u_5 is exactly the zero-carry restriction in (3), including for J=[0,1]. Each one-deleted term uses the same law after relabeling the y slots. Thus the inequality holds for Lebesgue-a.e. S with R^{*3}(S)>0. At the remaining S it follows from H^{*3}≤R^{*3}+3D*H*H, by expanding H=R+D and using positivity. Integrating over S gives
$$
       \int_J r\le 2w/3,
       \qquad \limsup |a(U)\cap J_q|^3/N\le(16/27)w^2.
$$
The following localization improves its coefficient.

## Six local heights and four arbitrary marks

Let u be an interior Lebesgue point of r, put p=r(u), and let J be the centered interval of width w about u with w<1/3 and J contained in (0,1). When all six heights belong to J the congruence forces exact equality of integer sums: both three-term height sums lie in one interval of width 3w<1. Thus no sextuple in this restricted ensemble is completely kept.

For each fixed such J, (3) computes the q-limit of its mass and the mass of every choice of colors on x_1,x_2,x_3,y_1, conditional on all six heights lying in J. In the integral the condition on the last coordinate is precisely S-u_4-u_5∈J, since a second integer translate cannot occur when all six heights are in J. The unnormalized all-uncolored integral equals c_0 w^5 with
$$
 c_0=\int_{[0,1]^5}1_{[0,1]}(z_1+z_2+z_3-z_4-z_5)\,d\mathbf z>0.
$$
Translation and common scaling give this equality; positivity follows from any sufficiently small cube centered at (1/2,...,1/2). For each color test, keep this common integration region and replace each of its at most four nonconstant factors by p or 1-p. By telescoping products of factors in [0,1], the absolute error is at most
$$
    4w^4\int_J|r(s)-p|\,ds=o(w^5).
$$
After normalization by c_0 w^5 the resulting local probabilities tend to those for four independent marks with respective keep probabilities p. The order of limits is first q→∞ for fixed J and then w→0. This also holds for all choices obtained by swapping the triples. Complete six-color distributions need not converge uniquely; the four-slot marginal conclusions and the exact impossibility of complete retention suffice.

Let I and L count deleted labels on the first and second triple under the all-six-in-J law. In the two successive limits, I and L separately tend to binomial(3,1-p), and E[L 1_{I=k}] tends to 3(1-p) times its limiting I=k probability, with the symmetric version as well. Each identity is a finite sum of the four-slot probabilities just obtained. With arrays A=(8,-3,2,0), B=(-5,1,-1,0), the pointwise values of A_I+A_L+L B_I+I B_L in rows I=0,1,2,3 are
$$
 (16,0,0,-7),\quad(0,-4,0,0),\quad(0,0,0,-1),\quad(-7,0,-1,0).
$$
They are bounded by 16 times the indicator I=L=0. The latter vanishes exactly for the restricted sextuples. Thus with K distributed as binomial(3,1-p),
$$
  0\ge 2\,\mathbf E[A_K+3(1-p)B_K]
     =2p(33p^3-37p^2+15p-3).
$$
The derivative of the cubic is everywhere positive because its leading quadratic coefficient is positive and its discriminant is negative. It follows that p≤p_* at almost every u. Integration and subsequence compactness give (1). Finally M/q^3→1/2 gives (2).

## Other fixed even compression factors

For any fixed even integer d dividing q^3-1 along the sequence, put M=(q^3-1)/d, and use the associated canonical representatives. The same opposite-product ensemble gives a congruence modulo M because -1 belongs to its multiplicative kernel. Each fixed nonzero Fourier mode of the new height again pulls back to a nonprincipal character of the full extension group once M is sufficiently large. This is all the proof uses about the modulus until converting the final units in (2).

For completeness, choose at most one representative label per attained exponent before applying the disjoint-root argument. If counting the labels themselves this discards O(d) elements: for each kernel element zeta other than one, a coincidence implies x-zeta y=(1-zeta)theta. For zeta in the base field this is impossible. For zeta outside, linear independence of 1 and zeta over the base field gives at most one ordered pair. For d=4 the condition 4 dividing q^3-1 implies q=1 modulo 4, so the kernel is entirely in the base field and no deletion is needed.

With this modification the local bound (1) holds for every such fixed d; the conversion in (2) has coefficient d p_*^3 in place of 2p_*^3. In particular d=4 gives d p_*^3<0.990069<1 already from the rational bracket above (approximately 0.99006369). Thus both the halved and quartered families, at macroscopic window scales, fall strictly below the conjectural interval coefficient one. The assertion for d=4 applies along odd prime powers for which the quarter modulus is integral.

Primary finite-field input beyond the two companion manuscripts: N. Katz, An Estimate for Character Sums, JAMS 2 (1989), 197–200, https://web.math.princeton.edu/~nmk/old/estcharsums.pdf. This note is a written proof, without a Lean checker receipt for the sheaf or real-variable statements.
