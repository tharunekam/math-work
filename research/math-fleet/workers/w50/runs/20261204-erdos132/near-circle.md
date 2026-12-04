# A linear lower bound from a large concyclic subset

Let A be an n-point planar set, B the m points of A on a given circle of positive radius, and k=n−m. Let R be the number of positive distances realized by at least one and at most n unordered pairs of A.

For m≥3 and m>2k, there is an absolute constant C such that

    R ≥ (m−2k)/4 − C·m^(2/3).

In particular, for each fixed ε>0, a circle containing at least (2/3+ε)n points forces linearly many rare distances as n grows. For k=o(n), this gives liminf R/n ≥ 1/4. No angular spacing, algebraicity, or convexity assumption is imposed on B. The proof is a conventional mathematical argument. Only the separately identified components have Lean checks.

## Difference set of the angular positions

After a similarity, identify B with a subset of the circle group G=ℝ/(2πℤ). Let D=B−B and h=|D|. The length of a chord identifies exactly the nonzero differences d and −d. The antipodal difference can be its own negative. Hence h≤2J+1, where J is the total number of positive distances of A. At most n(n−1)/(2(n+1))<n/2 distances are frequent, since each uses at least n+1 pairs. Thus J≤R+n/2 and

    h ≤ 2R+n+1.                                             (1)

If h≥3m/2, equation (1) gives R≥(m−2k)/4−1/2 and proves the assertion.

If h<3m/2, D is a finite subgroup of the circle. Indeed, for d=b−c in D, the two m-element subsets B−b and B−c of D overlap in at least 2m−h>m/2 points. Thus more than m/2 elements x of B satisfy x+d∈B. For d,e∈D, both the set of x with x+d∈B and the set of x with x−e∈B have size greater than m/2. Some x satisfies both; then d+e=(x+d)−(x−e)∈D. The set is symmetric and contains zero. A circle subgroup of order h is precisely the h-th roots of unity (every member is killed by h, and there are exactly h points killed by h). Therefore B is contained in the vertex set P of a regular h-gon on the same circle. In particular h≥m. The comparison uses h−m missing vertices, which may be anywhere.

## A new point supplies lengths absent from the entire regular polygon

If every point outside B is its center, at most the radius length leaves the rare set of B: every fixed chord has at most two incident partners at each point of B. A fixed B-vertex sees at least (m−1)/2 distinct lengths. This treats k=0 too.

Otherwise take a noncentral point x outside the circle. Of the h polygon vertices, at most two lie at any given distance from x (intersection of two distinct circles). Hence they give at least h/2 distinct lengths. By the two cosine grids and quadratic elimination argument in regular-polygon.md, at most

    E(h,L) = 2+4L²+2h/(L+1)

are also chords of P, for 1≤L<h/2. Removing the h−m missing vertices destroys at most h−m distinct lengths. Thus at least m−h/2−E(h,L) different distances in A do not occur between any two points of B.

Discard the radius length if necessary. Each other such length has at most 2k occurrences between points of B and points outside B. Each noncentral outside point sees at most two B-points at that length, and the center sees none. For any of these lengths to be frequent requires at least n+1−2k=m−k+1 pairs among the outside points. Those pairs are disjoint between lengths. Consequently

    R ≥ m−h/2−E(h,L)−1−binom(k,2)/(m−k+1).                (2)

Using the upper bound (1) on h in (2) gives

    R ≥ (m−k)/4 − E(h,L)/2 − 3/4 − binom(k,2)/(2(m−k+1)).

For m>2k one has binom(k,2)/(2(m−k+1))≤k/4. Choose L of order h^(1/3), with 1≤L<h/2. The finitely many small h can be absorbed in the universal constant. Since h<3m/2 this gives the advertised estimate.

## Regular polygon core

If B itself is a regular m-gon, set h=m directly in (2). The same proof works if there are other points on its circle outside the chosen regular core: a new point on that circle has no old chord distance to a vertex of the regular polygon unless it is also a vertex. For arbitrary k<m extra points, and with at least one noncentral extra point,

    R ≥ m/2 − E(m,L) − 1 − binom(k,2)/(m−k+1).

For k=o(m) the conclusion sharpens to R≥(1/2−o(1))m. The regular m-gon itself has floor(m/2) distance classes, so the leading constant is sharp over this configuration family. The center-only and no-outlier cases have at most one exceptional length. The original problem remains open for unrestricted sets; in particular this argument gives no uniform growth bound on sets that avoid large circles.
