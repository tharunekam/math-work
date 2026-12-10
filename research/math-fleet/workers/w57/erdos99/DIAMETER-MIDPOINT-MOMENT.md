# Common-center second moment of original diameter chords

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean-verified. Input:
DIAMETER-STAR-CUBIC-BUDGET.md (global isoperimetric and support derivative
budget) and the original diameter chord theorem from DIAMETER-COUNT.md.
This gives a necessary geometric condition on the original configuration;
it does not assert the exact unit triangle.

## 1. Exact two-chord inequality (independent of optimality)

In any planar one-separated set of diameter D, orient two diameter pairs
(p,q), (r,s), with v=p-q, w=r-s, centers m=(p+q)/2, m'=(r+s)/2.
Write d=m-m'. Both crossed differences d+(v+w)/2 and d-(v+w)/2
have norm at most D. Taking the maximum of their squared norms gives

    |d|^2 + |d dot (v+w)| <= |v-w|^2/4.                 (1)

In particular |m-m'| <= |v-w|/2. This remains true on reversing
either pair, so the centers form a 1/2-Lipschitz map on the finite
set of diameter directions with chord distance modulo antipodes.
For small angular gaps, the component of the center difference
along v+w is of quadratic order in the gap; (1) gives the exact
bound without requiring disjoint endpoints. The identity uses
only |v|=|w|=D and the two crossed diameter constraints.

## 2. A global bound on the original midpoint second moment

Let A be an ORIGINAL n-point one-separated global diameter optimizer
with D>=1600. Translate by the first-harmonic center of the convex hull
H, as in DIAMETER-STAR-CUBIC-BUDGET.md. Denote its support function
by h(theta), its mean by h0 and its derivative energy by E.
The earlier global comparison using Oler's packing inequality and
translated triangular-lattice disk averaging proves

    E = integral_0^(2pi) (h')^2 <= 4 pi D/3,
    D/2-1 <= h0 <= D/2,
    |h-h0| <= 6 sqrt(D).

In particular H contains the origin and lies in the disk of radius D:
the last support estimates give 0<h(theta)<=D for every theta.
The hull is a polygon, so h is Lipschitz, piecewise smooth, with
h''=-h away from its finitely many edge-normal angles and only upward
jumps of h' at those angles. Thus h'' >= -D in distributions.
The inequality |h'|<=D holds almost everywhere because each maximizing
vertex has norm <=D.

Write k for the number of unordered original diameter pairs. The 2k
oriented vectors of length D are distinct and one-separated (the
crossed-diameter identity of DIAMETER-COUNT.md, equivalently
|v-w|^2 >= |p-r|^2+|q-s|^2). The cyclic angular separation is at least
2 arcsin(1/(2D)) >= 1/D, hence k<=pi D. Each oriented diameter direction
theta has unique maximizing vertex p and unique minimizing vertex q:
if |x-q|<=D then 2(p-q) dot (x-p) <= -|x-p|^2. Thus h is differentiable
at both theta and theta+pi. For the midpoint m of the chord, in the
orthonormal basis u(theta),u'(theta),

    a=m dot u = f(theta),    b=m dot u' = h'(theta),
    f(theta)=(h(theta)-h(theta+pi))/2.

The latter identity follows because p-q=D u, so p,q have equal
u' coordinates. The function f is the odd-frequency part of h:
it has no first harmonic by the choice of center. Periodic Parseval
therefore gives integral f^2 <= (1/9) integral (f')^2 <= E/9.
Also f is D-Lipschitz, by the derivative bound on h.

Set delta=1/(2D). At each oriented direction choose a one-sided
interval I of length delta, forward if b>=0 and backward otherwise.
These intervals have pairwise disjoint interiors even if orientations
are mixed, because the center angles are separated by >=2 delta.
If b>=0, the lower derivative bound h''>=-D gives
h'(theta+t)>=b-Dt for a.e. 0<t<delta. For b<0 it gives
h'(theta-t)<=b+Dt for a.e. 0<t<delta. This can also be checked by
integrating -h between the nonnegative jumps of h'. Consequently
|b|<=|h'(s)|+1/2 for almost every s in I. Similarly
|a|<=|f(s)|+1/2 by Lipschitz continuity. Squaring and using
(x+y)^2<=2x^2+2y^2 yields

    delta a^2 <= 2 integral_I f^2 + delta/2,
    delta b^2 <= 2 integral_I (h')^2 + delta/2.

Sum over all 2k directed chords. Reversing a chord negates both
coordinates, so each squared midpoint coordinate is counted twice.
After division by 2 delta we obtain

    sum_unordered a^2 <= 2D E/9 + k/2,
    sum_unordered b^2 <= 2D E + k/2.

Using E<=4 pi D/3 and k<=pi D gives the explicit original moment bound

    sum_unordered |m|^2 <= (80 pi/27) D^2 + pi D < 10 D^2.   (2)

For the strict numerical comparison it suffices to use pi<22/7 and
D>=1600. The center used here is one common center for every chord,
not a separate translation for each chord or a selected minimizer.

There is also a uniform bound. If b is nonzero, integrate on its
favorable side for length |b|/(2D)<=1/2. The same derivative bound
gives |h'|>=|b|/2 almost everywhere on that interval. Thus
E>=|b|^3/(8D), whence |b|<4 D^(2/3). Meanwhile
|a|<=6 sqrt(D)<=2 D^(2/3) for D>=1600. It follows that every
original diameter midpoint has norm <5 D^(2/3).

## 3. A central subfamily and a disjoint matching

If A is triangle-free, the previously accepted original chord count
gives k>=D. By (2), fewer than D/2 unordered diameter pairs have their
midpoints at distance >=sqrt(20D) from the common center. Hence more
than D/2 chords have both endpoints paired approximately antipodally
about that center, with midpoint norm <sqrt(20D).

This subfamily has a vertex cover number c>=sqrt(D)/300. To check,
apply the earlier cubic degree bound

    sum_(p) (d_p-1)^3 <= 36 pi^3 D^2

over original diameter endpoints (d_p is the full diameter degree).
For a cover C of the subfamily, sum_(p in C) d_p >= D/2.
If c>=D/4 the desired result follows. Otherwise
sum_(p in C)(d_p-1)>=D/4 and Holder gives
(D/4)^3 <= c^2 * 36 pi^3 D^2. Thus
c^2>=D/(2304 pi^3)>D/90000 (using pi<22/7).
A maximal matching of the subfamily has its endpoints as a cover,
so it has at least sqrt(D)/600 disjoint ORIGINAL diameter chords
whose midpoints all lie in the same radius-sqrt(20D) disk.

These are long diameter chords, not the positive-density near-unit
nonunit matching from the separate arithmetic theorem. The moment
bound and common-center matching are necessary conditions on an
original optimizer and use genuine global optimality only through
the earlier area/perimeter energy estimate. No claim of independence
of the two matchings or an exact triangle follows. In particular a
regular odd ring can be nearly centrally paired, so further work
must combine this with an integer-surplus replacement or exact
contact constraints to exclude that type of boundary mechanism.
