# Exterior points and disjoint planes when each line has four points

In every finite balanced three-dimensional Lobachevsky linear space with four-point lines, given a plane P and a point O outside P, at least one plane through O is disjoint from P. This conclusion holds without a representation or a symmetry hypothesis.

Use the incidence notation and projection partition of DisjointTriplePlanes.md. Put s=n+1 for the planar line-pencil size, m=3s+1=3n+4, and t for the number of source planes through each line. The Lobachevsky axiom gives s≥6, so n≥5. The point residue at O has 1+nt directions and t(1+nt)/s lines. The projection of P has m points, with ms/4 secants and m(t−s) tangents. Thus E=t(1+nt)/s−ms/4−m(t−s) counts the planes through O disjoint from P.

Suppose E=0. After clearing denominators,

$$
4nt^2-4(3n^2+7n+3)t+3(3n+4)(n+1)^2=0.
$$

Reducing modulo n gives n dividing 12(t−1). Therefore j=12(t−1)/n−18 is an integer. Substitution of 12(t−1)=n(j+18) into the quadratic and cancellation of the positive factor n gives

$$
j^2n^2=(432+60j)n+324+36j.
$$

In particular j is nonzero. With |j|≥1, the right-hand side is at most (492n+360)j², since both 1 and |j| are bounded by j². Cancelling j² gives n²≤492n+360. For n≥493, n(n−492)≥493>360. Thus n≤492.

Completing the square in the original quadratic gives

$$
(2nt-(3n^2+7n+3))^2=12n^3+34n^2+30n+9.
$$

DisjointFourPlanes.lean checks that the right-hand side lies strictly between consecutive integer squares for every n from 5 through 492. This contradicts E=0. Since E counts planes, at least one such plane exists.

The basic incidence equation is the four-point-line specialization of the counting method of N. Durante, V. Napolitano and D. Olanda, [On regular planar spaces of type (k,n)](https://www.academia.edu/17923148/On_regular_planar_spaces_of_type), section 4. The divisibility argument supplies an upper bound on n whenever an individual exterior pair has E=0. All algebra and the finite range can be independently checked with ordinary integer arithmetic. Neither an elliptic-curve integral-point database nor an unbounded search is required.
