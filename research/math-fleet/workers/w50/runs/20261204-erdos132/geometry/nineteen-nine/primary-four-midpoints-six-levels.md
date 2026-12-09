# Clean observers of the two-rectangle core use at most five spokes

In the one-rare nineteen-site, nine-distance problem, four antipodal pairs on one circle form two rectangles with parallel sides, and their eight endpoints already generate all nine distances. Any off-circle site whose distances to those endpoints are strictly shorter than their antipodal chord uses at most five distinct spoke lengths. The conclusion applies to every non-endpoint when the antipodal chord is the board diameter.

Write their axes at angles θ,−θ,φ,−φ. Set a=cos(2θ), b=cos(2φ), u=cos(θ+φ), v=cos(θ−φ). The eight non-diameter squared levels on a unit circle are P=2±2a,2±2b,2±2u,2±2v. These have four distinct, nonzero absolute cosine magnitudes, strictly less than one. The identities a+b=2uv and ab=u²+v²−1 hold.

For a clean off-circle observer z let δ=2(|z|²−1)≠0. Its spoke palette is symmetric under p↦4+δ−p, while P is symmetric under p↦4−p. Consequently each used spoke p lies both in P and P+δ. If six distinct spokes are used, the step-δ graph of P has at least six edges. It is either one path on eight vertices or two paths. In the two-path case reflection about 2 interchanges the paths, so each has four vertices; two preserved paths would have the same midpoint and parity and would overlap. This implication includes observers with seven or eight distinct spokes, since each demands still more step edges.

For one path the eight elements of P are centered at 2. Therefore a,b,u,v form a signed permutation of h,3h,5h,7h. Put their signed multipliers A,B,U,V. Eliminating h between the two cosine identities gives (A+B)²(U²+V²−AB)=4U²V². None of the 24×16 assignments satisfies this integer identity.

For two paths there are real c,h with h≠0 such that a,b,u,v form a signed permutation of c−3h,c−h,c+h,c+3h. Let t=c/h and write their signed affine factors as A,B,U,V. The first cosine identity gives h=P0/Q0, where P0=A+B and Q0=2UV are both nonzero. The second gives
$$
 P0²(U²+V²−AB)−Q0²=0.
$$
Changing the orientation of the two arithmetic runs if necessary takes δ=4h and |z|²=1+2h. The six available spokes in their intersection give projections 4 z·u_i=4h x_i, where each x_i is one of ±(t−2),±t,±(t+2). Overall sign permits fixing x_1 to one of the three unsigned representatives.

The Gram matrix of the first two axes has diagonal one and off-diagonal a. Thus the other two projections must obey
$$
 (1−a²)x_3=(v−au)x_1+(u−av)x_2,
$$
$$
 (1−a²)x_4=(u−av)x_1+(v−au)x_2,
$$
and
$$
 h²(x_1²+x_2²−2ax_1x_2)=(1+2h)(1−a²).
$$
Substitute the rational expressions a=P0A/Q0 and h=P0/Q0. Every equation becomes an integer polynomial in t. The checker excludes zeros of P0,Q0, the cosine factors, frame degeneracy and collisions between absolute magnitudes. Of the 384 angular assignments 320 have a nondegenerate polynomial factor. Each gives 3×6³ projection assignments, totaling 207,360. The gcd of the cosine, two projection and norm equations is constant in every case. Consequently six or more distinct spokes cannot occur.

The source is primary-four-midpoints-six-levels.cjs and its direct output is primary-four-midpoints-six-levels.json. This is an ordinary finite exact proof.
