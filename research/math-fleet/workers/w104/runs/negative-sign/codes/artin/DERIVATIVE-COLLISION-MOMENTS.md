# Exact derivative collision and Walsh fourth moments

Let Q=2^m and f(x)=x^d on F_Q with f(0)=0. Write N_y for the number of x satisfying f(x+1)+f(x)=y. If a,b are coprime nonzero signed checks, b is a unit modulo Q−1 and d is the positive representative of a/b, the following bridge gives the actual derivative's second moment from the two-zero code. With A_j counting distinct j-element subsets of F_Q^× on which both check sums vanish,

    Σ_y N_y(N_y−2) = 24(A₃+A₄)/(Q−1).

Indeed t↦(t^b,t^a) ranges over the nonzero graph positions. Add (0,0). Every four-element zero-sum graph set contributes 24 orderings. In a chosen ordering the first pair has a unique nonzero increment h, which is also the sum of the last two input coordinates. The two derivative outputs agree; write their common value c. For fixed (h,c) there are N_(h,c)(N_(h,c)−2) choices, since selection of the first representative excludes it and its mate from the second. Homogeneity changes output by the nonzero factor h^d, so summing over c gives the same total for each h. A set containing the zero graph point corresponds to a weight-three word, and every other set to a weight-four word.

There is a simple three-word analogue even when b is a nonunit. Count the ratios w∈F_Q^×−{1} with A=1+w^a and B=1+w^b both nonzero and A^b=B^a. Denote their count by s. The exact answer is 6A₃=(Q−1)s. For a nominated ordered pair (x,xw) its third position must be xk with k^a=A, k^b=B. The two equations have a unique solution by Bézout. It differs from 1 and w, since no nonzero single column can vanish and simultaneous power equality is injective. Each triple has six such presentations. For b a unit it follows further that N_1=s+2. Indeed the normalized two input coordinates in a triple are t^b and u^b with t^b+u^b=1 and t^a+u^a=1. Dividing by the third position supplies exactly s ordered choices, and the endpoints give two more.

For consecutive positive checks b=a+2, a odd ≥3, the preceding s equals precisely the number s_m of ordinary rational physical points above one in CONSECUTIVE-COLLISION-CURVES.md. Combining its exact boundary formula eliminates s_m altogether, even for nonunit checks:

    24(A₃+A₄)/(Q−1) = #C(F_Q) − 6(gcd(a,Q−1)−1).

Thus on admissible denominators the second factorial derivative moment is exactly the normalized curve count with one elementary periodic correction. For (3,5) the correction is 12[2|m] from its genus-13 point count. For (3,7), the genus-39 splitting curve in THREE-SEVEN-EXACT.md and A₃=2(Q−1)[6|m] give, for every m, the normalized count N_m−14[2|m]. In each case the provided finite numerator recurrence evaluates the expression at arbitrary m.

The full binary Walsh fourth moment follows by orthogonality. For W(u,v)=Σ_x(−1)^Tr(ux+vf(x)) one has

    Σ_(u,v) W(u,v)^4 = Q²(3Q²−2Q+24(A₃+A₄)).

In the fourth-power expansion every surviving ordered four-tuple has zero input and output sums. The tuples with repeated positions occur in three pairings of Q² choices each, with the Q constant tuples counted three times. All other tuples give the 24 orderings above. This proof also applies to nonpermutation powers on fields where the denominator is a unit.

For the complete exceptional four-uniform fields of 3/7 this determines the entire distribution: at m=7 the numbers of outputs with 0,2,4 inputs are 85,22,21; at m=8 the values are 140,104,12. The accompanying exhaustive small-field output also covers the APN degrees and four larger degrees, directly checking all second moments against the independent quartic curve recurrence.
