# Integer equality at the balanced signed-digit threshold

Let 0<y<2^l. Let R(y) be the minimum of max(P,N) among integer signed
binary representations of y, counting positive and negative terms separately.
Let f(theta,y) minimize theta P+(1-theta)N and let M be its maximum over
0≤theta≤1. For integer m≥2,

    R(y)>m  if and only if  M>m.

The paper proof supplements the archived sharp splice bound R≤M+1 in
joins/FINITE_STARTUP.md. In particular it settles the integer equality
case left by that estimate. It does not require any coin-system hypotheses.

## Carry paths and their exact two costs

Write y's digits b_0,...,b_(l-1) in increasing order. After carrying and
cancelling, each lower position has a signed digit in {-1,0,1}. Their
total has magnitude strictly less than 2^l. Thus the combined unnormalized
top part is either zero or one positive 2^l, and it can be replaced as
such without increasing either sign count. The normalized representations
are precisely the binary carry paths c_0,...,c_l with c_0=0, and lower
signed digit b_i+c_i-2c_(i+1). For b_i=0 the constraint is c_(i+1)≤c_i.
For b_i=1 it is c_(i+1)≥c_i. The terminal positive digit is c_l.

At a zero input digit the positive and negative indicators are respectively
c_i-c_(i+1) and c_(i+1). At a one input digit they are 1-c_(i+1) and
c_(i+1)-c_i. Sum and include the terminal digit to obtain

    P = popcount(y) - sum_(i<l,b_i=1) c_i,
    N = sum_(i<l,b_i=0) c_i + c_l.

For bookkeeping give index l a virtual zero digit. Minimizing the price
therefore maximizes the linear profit from selected carry indices, a one
index earning theta and a zero index costing 1-theta.

## Primitive moves on an exposed edge

Take an interior rational price theta=a/d in reduced terms. The feasible
carry paths are closed under componentwise minimum and maximum. Linearity
of the profit implies that optimal paths are closed under both operations
as well. Take the least and greatest optimal paths u,v. Their differing
indices form disjoint ordinary intervals on which u=0 and v=1. Switching
one whole interval from 0 to 1 respects both its boundary constraints,
because these external endpoints coincide for u and v. Each interval
has zero profit: switching it alone cannot improve u, and the sum over
all intervals is zero.

Within an interval let S_j be its cumulative profit up to index j,
starting at zero. For any interior cut immediately after a zero digit,
switching the prefix to 1 is feasible because the new boundary falls
from 1 to 0. Hence S_j≤0. After a one digit the suffix may instead be
switched on, so zero total profit gives S_j≥0. At the final index S_j=0.
Between the first and last index the cumulative sums obey

    -theta ≤ S_j ≤ 1-theta.

Indeed a positive value must occur after a one. Move forward to the end
of that run of ones. A subsequent zero must occur since the final sum
is zero. The sum immediately after that zero is nonpositive, proving
the stated upper bound at the previous peak. For a negative value use the
analogous run of zeroes followed by a one to obtain the lower bound.

Both endpoints of this interval lie strictly between -1 and 1. Moreover
each step is congruent to a/d modulo one. The length of a neutral interval
is consequently divisible by d, and exactly every multiple of d steps
within it has evened back to zero. Split the interval into consecutive
blocks of d indices. Each has d-a ones and a zeroes. Changing a whole
block from 0 to 1 therefore changes (P,N) by (-(d-a),a).

Contract every such block to a vertex. A boundary between adjacent blocks
says that selecting one of the two requires selecting the other in the
specified direction. This directed graph is a union of orientations of
paths, so it is acyclic. The constraints at the external endpoints of
the original intervals hold for either choice. Taking the blocks in an
order that selects each prerequisite first gives an optimal carry path
after every individual step, from u through v. This realizes every
integer lattice point of the segment of costs from u to v, since
gcd(d-a,a)=1. The price extremizers of smallest and largest signed
imbalance P-N are v and u respectively, by the two displayed cost formulas.

## The balanced threshold

The implication M>m ⇒ R>m is immediate. If M<m, the sharp splice
R≤M+1 and integrality give R≤m. Suppose M=m≥2. Because f(0)=0 and
f(1)=1, a maximizing price is interior. The minimum of finitely many
affine prices is concave. Its one-sided derivatives are the extreme
slopes P-N of the minimizing paths. They enclose zero at a maximum.
If an optimizing path has slope zero it has cost pair (m,m). Otherwise
two different integer affine forms agree there and the price is rational.
The segment between u and v contains (m,m), since their imbalances
enclose zero and all their costs obey theta P+(1-theta)N=m. The primitive
block argument realizes this integer point, proving R≤m.

## Counting by a disjoint crossing

For each y with R(y)>m the set of prices with f(theta,y)>m is one nonempty
open interval with endpoints in (0,1). Its left endpoint is the unique
price where f=m and its right derivative is positive. Conversely such a
crossing proves R(y)>m. At that price pick an optimal path of smallest
slope D=P-N; the right derivative is exactly D. Thus D>0 and the
crossing price is (m-N)/D. Canonical paths use at most l+1 terms, so
its reduced denominator is at most l+1. Writing this fraction as a/d,
the integers P,N equal m+(d-a)k,m-ak respectively, for a positive integer k.
In particular a≤m. Summing the counts of these crossing events over the
distinct reduced fractions counts each bad word exactly once.

At price a/d, the pair consisting of integer price and its right
derivative is the lexicographic minimum of (aP+(d-a)N, P-N). The
ordinary scalar recurrence acts on these pairs with positive-unit
increment (a,1) and negative-unit increment (d-a,-1). This provides
a finite exact counter for the disjoint events, with no integer
Pareto-profile enumeration. Its computational reach is a separate issue.
