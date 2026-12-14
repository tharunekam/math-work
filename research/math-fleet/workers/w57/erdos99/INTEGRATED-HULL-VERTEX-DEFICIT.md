# Integrated regular hull: quadratic vertex deficit and exclusion of the full-contact model

2026-12-14, w57 support only. Original root remains open. Written proof; no new Lean acceptance claimed. Inputs: INTEGRATED-REGULAR-HULL.md, commit 7ba189f9af40c84fe76d0d6b8cf52f86fdd6b621; its exact track-pair accounting and conditional regular-hull classification.

## Statement

Under the hypotheses of that classification, let G be the integrated plane contact graph with s vertices, r unoriented unit-line classes, and regular 2r-gon unit hull. A is the original triangle-free global optimizer of n sites and diameter D. Either G contains all original sites, or G is the original-coordinate skeleton with exterior labels having the strict slack property specified in the classification. Then

    s <= 1 + r + binom(r,2) - (r floor(r/3) - E)/2
      <= r^2/3 + 5r/6 + 1,

where E = r/3 if 3 divides r, and E = 0 otherwise. In particular

    n-s >= (pi/(2 sqrt(3)) - pi^2/12) D^2 - (5 pi/12) D - 1.

The leading coefficient is positive (about 0.08443). For D >= 160 the right side is positive. Consequently the entire original optimizer cannot satisfy the integrated strictly convex unit-hull model for D >= 160. In the slack-skeleton variant, a quadratic number of original sites must lie outside G (not necessarily outside its geometric hull).

## Proof of the face count

Let 2k_F be the side count of a bounded face. Euler and the edge-face incidence sum, with hull length 2r, give

    s = 1 + r + sum_F (k_F - 1).

Indeed 2e = 2r + sum_F 2k_F and s-e+number_of_bounded_faces=1. The exact track-pair identity of the preceding result gives sum_F binom(k_F,2)=binom(r,2). Thus

    s = 1 + r + binom(r,2) - sum_F L(k_F),
    L(k) = binom(k,2) - (k-1) = (k-1)(k-2)/2.

Call a pair of direction classes forbidden when its acute line angle is <= pi/3. There are T = r floor(r/3) such pairs in the regular spectrum, and each occurs in exactly one face. Write t_F for the forbidden pairs hosted by F.

A rhombus cannot host any forbidden pair: its short diagonal would have length <=1, with equality producing an original unit equilateral triangle. Hence t_F=0=L(2).

For k>=4, 2L(k)=(k-1)(k-2)>=k(k-1)/2=binom(k,2)>=t_F.

For k=3, consider the three consecutive positive line-angle gaps g1,g2,g3 modulo pi; their sum is pi. They are also the successive exterior turning angles of the centrally symmetric unit hexagon, repeated twice. Every one is strictly below 2pi/3: the chord between the endpoints of the two consecutive sides has length 2 cos(g_i/2), which must be >1 by original one-separation and triangle-freeness. If all three class pairs are forbidden, then each g_i either is <=pi/3 or is >=2pi/3 (the acute line angle is min(g_i,pi-g_i)). The latter is excluded. Since their sum is pi, all three must equal pi/3. Such a triple occurs in the regular spectrum only if 3 divides r, and then there are exactly r/3 possible triples {j,j+r/3,j+2r/3} with j modulo r/3. No triple can occur in two different faces, by the exact track-pair identity. Let H be the number of such exceptional hexagons, so H<=E. All other hexagons satisfy t_F<=2=2L(3); the exceptional ones satisfy t_F=3=2L(3)+1.

Summing yields T <= 2 sum_F L(k_F) + H <= 2 sum_F L(k_F)+E. Substitution proves the first bound. Writing r=3q+a with a in {0,1,2}, if a=0 the resulting upper bound is r^2/3+2r/3+1; if a>0 it is r^2/3+(1/2+a/6)r+1. All imply the stated uniform estimate.

## Global diameter comparison

For any d<D, a random translate of the unit triangular lattice has expected number pi d^2/(2 sqrt(3)) of sites in a disk of diameter d, by integrating over a fundamental parallelogram of area sqrt(3)/2. Thus some translate attains at least this real expectation. If n were strictly smaller than pi D^2/(2 sqrt(3)), choose d<D sufficiently close to D so that this expectation exceeds n, and take n of the resulting lattice sites. This contradicts true global optimality. Therefore n>=pi D^2/(2 sqrt(3)). The classified hull has D=1/sin(pi/(2r)), so r=pi/(2 arcsin(1/D))<=pi D/2, by arcsin x>=x for x in [0,1]. Combining gives the asserted bound on n-s. Positivity for D>=160 follows for example from 3.14<pi<22/7 and sqrt(3)<1.733: the quadratic coefficient exceeds 0.082, and the linear coefficient is less than 1.31. The same estimate in the exact leading constant gives asymptotic missing fraction at least 1-pi sqrt(3)/6 of n when n is compared to its lower bound (more precisely s/n <= pi sqrt(3)/6 + O(1/D)).

## Scope and next gap

This excludes a whole conditional class of original optimizers without requiring any estimate of the verified near-unit matching. It also strengthens the earlier conditional regular-hull result: a dense original optimizer cannot have all its sites in that integrated contact graph. The slack skeleton could still contain only part of A, with the remaining labels inside large defect faces. The new vertex deficit is a lower bound on their number, not an upper bound on their capacity. It does not force exact equality for the original near triangles and does not eliminate arbitrary nonintegrated graphs. No new kernel replay or independent review is claimed.
