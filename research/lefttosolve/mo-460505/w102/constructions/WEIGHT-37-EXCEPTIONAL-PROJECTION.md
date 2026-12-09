# Weight-37 exceptional singleton hosts must have equal quotient planes

Scope: regular elementary-abelian ternary translation witnesses at (2187,3,27). This is conditional, not the registered root theorem. Inputs: WEIGHT-37-NO-THREE-DISJOINT-HOSTS.md (4988cc28d629e6ec5bd0c899e83c8f7a3bb4be0c), WEIGHT-37-NO-EXTERNAL-CROSSING.md (83c7c21f425c26b7385f403504ba0cc251959a5b), and the opposite-sign argument 9afcb7ab6a45c6812c007f2d0122267b618cb428.

**Theorem.** If a four-dimensional vector section U has weight 37, the two exceptional singleton hosts have the same image in V/U (a two-dimensional vector plane). The different-projection case is impossible.

## Exterior slices

The previous theorem leaves fourteen crossing secant hosts and exactly two singleton hosts E1,E2 whose directions in U are nonshort, of opposite quadratic signs. Every other host contains at least one internal short. Write M for exterior weight and h for crossing planes in a slice, r=0,1,2 for the number of exceptional lines contributed by E1,E2. Each exceptional host projects to a two-dimensional subspace in the three-dimensional quotient, giving four exceptional lines in four slices. Two different projected subspaces have exactly one common projective point, hence exactly one slice with r=2.

Every r=0 or r=1 slice satisfies 2h+3M<=18. For r=0 this is the clean-slice inequality (the relaxed weighted-cap census suffices). For r=1 this is exactly the formal-nonshort-line inequality in WEIGHT-37-NO-THREE-DISJOINT-HOSTS.md, including its independent exact multicover exclusion of M=6,h=1: its proof only used the point-count contribution of one affine line without internal shorts, which the actual exceptional line supplies. No constraints on the origin of the exceptional line were used.

## Two-line slice

Write r_t for the number of exceptional lines through an exterior short t; k_t counts its crossing secant hosts. The missing internal label count remains 9-3w(t)+r_t-k_t, so w(t)<=3 because r_t<=2. For each distinct pair t,u, the six collision clauses from SATURATED-SOLID-EXTERIOR.md give
    3(w(t)+w(u)) <= 12+r_t+r_u.
In particular the pair sum is <=4 unless one point is a common point of both lines and the other is on at least one line. The two directions are distinct, hence the lines have at most one common point and the exceptional pair sum is <=5. The five-space incidence bound gives e+2M<=29 for positive exterior support size e. All support points form an affine cap with nonshort pair differences.

Let B_s(j) be tangent-bin weights, F_s(j) the number of the two exceptional lines lying in that bin, and T'=sum_s min_j(B_s(j)-F_s(j)). The total number of real short-direction singleton lines is L=M+25-3h. Each exceptional direction belongs to four tangent planes, so sum_s,j F_s(j)=8. Counting tangent-bin multiplicities gives
    L_s+sum_j F_s(j)>=M-3 min_j(B_s(j)-F_s(j)),
whence
    h<=11-3M+T'.
If all pair sums are <=4 then T'<=T, the ordinary tangent score of the relaxed census. Its maximum T for M=0..11 is 0,0,0,2,4,6,9,10,12,13,15,15 (larger weights absent). Nonnegative h therefore gives 2h+3M<=22.

Suppose some pair sum is 5. The lines intersect at a positive-weight point t, the distinguished member of every pair of weight sum 5. Necessarily w(t)=2 or 3. Translate t to zero. Reduce its weight by one, yielding weight M'=M-1 and a cap satisfying all the ordinary relaxed pair bounds. If w(t)=2, there is a weight-three point on a line and every other weight is one: a weight-three point other than t can have no weight-two partner except t. If w(t)=3, all weight-two points other than t are on the two lines, with at most one per line by the cap property. Thus the adjusted weighted cap has one of the three special patterns:
    distinguished weight 2, one other weight 2, all remaining weights 1;
    distinguished weight 1, one other weight 3, all remaining weights 1;
    distinguished weight 2, two other weights 2, all remaining weights 1.
In particular M'>=4.

The two directions of opposite quadratic signs span either a secant or an external line (they cannot span a tangent by the earlier sign lemma). A secant lies in no tangent plane and an external line lies in exactly two tangent planes, as previously counted. Hence at least six of the ten tangent planes contain one or both exceptional directions. In each such plane, at least one exceptional line lies in the bin containing t; therefore subtracting F_s(j) decreases that bin by at least one. The other at most four tangent planes contribute at most one extra to the minimum relative to the adjusted cap. If T_adj denotes the ordinary tangent score for M', we have
    T'<=T_adj+4,
    h<=12-3M'+T_adj,
    2h+3M<=27-3M'+2T_adj.
The relaxed census rules out M'>=9 because h would be negative. For M'=4,5 its scores 4,6 already suffice for a bound of 24. For M'=6,7,8 the following exact restricted census gives the sharper required maxima.

## Independent restricted tangent census

Fix the distinguished adjusted support point at zero. Enumerate affine caps with nonshort pair differences and assign the three patterns above, ignoring the extra positional requirement that the heavy points be on the two lines. This is a relaxation, not a search over actual global hosts.

The entries below are (weighted assignments, maximum ordinary tangent score). Patterns correspond in order to the three cases above.
|M'|2,2|1,3|2,2,2|
|---|---|---|---|
|4|(60,0)|(60,0)|not possible|
|5|(2640,2)|(2640,2)|not possible|
|6|(41400,6)|(41400,4)|(1320,4)|
|7|(294960,8)|(294960,7)|(41400,6)|
|8|(1013820,10)|(1013820,9)|(442440,8)|

Independent JavaScript vector-list recursion and C++ physical-coordinate recursion agree on all displayed counts and maxima. The latter program compiled with g++ -O3 -std=c++20 and exited zero. Its published byte-identical source has Git blob 178118ed0aaddbb17cbfa6660e7bf1b79d07a8ca, SHA-256 20b51d16369bdd605c1817dd4cb1b1aef06b869e6e1ad7e9d46babc695f8ac13, commit 77c92f990f2845162a3425720b5aa07c6fb8b1d8. The JavaScript census is also archived at 6edeac33f892d134da3d8afbd3707675c618c130. The C++ source is the exact independently executed replay of every displayed row.

Substitution gives 2h+3M<=24 in the pair-sum-five case as well. Thus all two-line slices satisfy this bound.

## Global contradiction if projections differ

The total of 2h+3M over thirteen slices is 2*14+3*(108-37)=241. If the two quotient planes differ, precisely one slice has two exceptional lines and the other twelve have at most one. Their bounds give at most 12*18+24=240, contradiction.

Hence the two projected planes are equal. Four slices in their common quotient plane have two exceptional lines and the other nine have none. The preceding bound alone does not exclude this final case; it requires sharper two-line multicovers or a global compatibility argument. No constructive reservation is changed. No Lean-kernel acceptance or root solution is asserted.
