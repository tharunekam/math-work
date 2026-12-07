# Quantitative small-relation obstruction at the diameter hull

December 7, w57 generation 2. Written mathematics, not a Lean receipt. This extends the uniform endpoint count in RHOMBIC-SHEARS.md to any number of generators, and uses the actual optimizer rather than a new minimum-contact representative.

## Proposition

Let A be a global fixed-cardinality planar minimizer with attained minimum separation 1 and diameter D>1. Let B be its original diameter-spanning unit component, and use the componentwise translations already proved to internalize all diameter chords in B, leaving the internal vectors unchanged. Let b=|B| and let u_1,...,u_r be representatives of its distinct unoriented contact directions. Suppose D>r.

Then at least one of the following holds:

1. A simple contact cycle has nonzero signed count vector k in Z^r, with sum |k_j| <= b and sum k_j u_j = 0.
2. There are two distinct oriented consecutive-edge vectors x,y of the convex hull of the internal diameter endpoints, each of norm at most L=3 pi r/2, with

       0 < |x-y| < 3 pi r / (sqrt(1+D/(3r))-1).

   In particular x-y = sum k_j u_j for a nonzero integer vector k with sum |k_j| <= 2(b-1). The two oriented edges need not meet, nor be contacts.

The same conclusion in (2) holds with any L>pi r and upper bound 2L/(sqrt(1+D/r-pi D/L)-1). The first alternative is an exact relation in the original directions; the second gives a small nonzero combination, not a short original intersite distance.

## Proof

If the signed coordinate labels are inconsistent, the closed walk decomposition in DIRECTION-RELATIONS.md supplies alternative 1. Otherwise embed B by its consistent integer labels as in MARKED-RUN-CONTRACTION.md. Denote the internal diameter endpoint set by H and its cardinal by h. Each endpoint is exposed: if a,b realize D, the linear functional with normal a-b is uniquely maximized on A at a, by Cauchy and |p-b|<=D for all p. Thus H consists entirely of vertices of its convex hull, in strictly convex cyclic order when h>=3.

The marked-level contraction of that note shows there is an original internal diameter chord w with w dot e >= D^2, where e counts signed rigid one-step marked gaps on the r coordinate chains. Since each coordinate has at most h marks, |e|<=r(h-1). Hence D<=r(h-1). Since D>r, h>=3. This inference uses actual global optimality and the exact contact-preserving same-cardinality interpolation; it does not assume all of A is on a lattice.

Orient the h boundary edges cyclically. Their vectors are distinct: the positive exterior turns of a strictly convex polygon sum to 2 pi, so no two edges have the same oriented direction. Their lengths sum to the perimeter, which is at most pi D by the planar convex projection formula (width in any direction is at most D).

Let N be the number of these edges of length at most L, for L>pi r. If h-N>0 then their remaining lengths sum to more than L(h-N), and hence N>h-pi D/L. If h-N=0 the same strict inequality holds because pi D/L>0. Consequently

       N > 1+D/r-pi D/L > 1.

Let delta be the smallest distance between two of the N distinct vectors. The open disks of radius delta/2 about them are pairwise disjoint and contained in the disk of radius L+delta/2 centered at zero. Comparing areas gives N(delta/2)^2 <= (L+delta/2)^2, hence delta<=2L/(sqrt N-1) < 2L/(sqrt(1+D/r-pi D/L)-1). Choose a pair realizing delta. For L=3 pi r/2 the displayed bound follows. Each edge vector is a difference of B sites, hence a signed sum of at most b-1 contact steps by connectedness; subtract the two sums to obtain the asserted integer coefficient bound.

## Discrete endpoint support corollary

Under the consistent-label hypothesis suppose the h endpoints lie in a translate of any additive subgroup Gamma of the plane with |g|>=rho>0 for every nonzero g in Gamma. No constraint on the other sites or the generating unit directions is needed for this corollary. The two edge vectors lie in Gamma, so their nonzero difference has length >=rho. The preceding result gives

       D < 3r ((1+3 pi r/rho)^2-1).

In particular, if r and the subgroup separation rho are bounded uniformly (r above, rho below), no sufficiently large diameter can occur with consistent labels. If the whole diameter component is in such a coset, the alternative for large D is therefore an actual nonzero signed relation on a simple contact cycle, with the count bound above. If rho=1 and r=3, the bound excludes consistent labels for D>=9*((1+9*pi)^2-1), which is less than 7710. The earlier rhombic two-direction estimate can be sharper at small r.

## Gram arithmetic corollary

If q is a positive integer for which 2q (u_i dot u_j) is integral for every i<j, the squared norm of every integer combination of the directions is a multiple of 1/q. For consistent labels the nonzero combination above must therefore have length at least 1/sqrt q. Rearranging yields

       q > (sqrt(1+D/(3r))-1)^2/(9 pi^2 r^2).

For D>=9r, the numerator is at least D/(12r): writing t=D/(3r)>=3, sqrt(1+t)-1 >= sqrt(t)/2, since 3t/4 >= sqrt(t) when t>=16/9. Hence q>D/(108 pi^2 r^3) in this range. (The stronger exact bound above applies for D>r.)

Thus bounded common Gram denominators and bounded direction count force a nonzero signed cycle relation at large diameter, without assuming every site is on the same lattice. In a triangular lattice this alternative need not exhibit three sites forming a triangle; a cycle relation can enclose a missing region. The bound is on Gram denominators, not on the denominator of each short edge separately, so it does not contradict the existing nonunit matching result directly.

## Remaining obligation

This quantifies the failure of a discrete-direction approach: to finish the unrestricted root one must handle inconsistent cycles or prove sufficiently strong direction-count and Gram-arithmetic restrictions, and still deduce an exact triangle in the original placement. No Lean checker was run for this note. No root or canonical statement is claimed.
