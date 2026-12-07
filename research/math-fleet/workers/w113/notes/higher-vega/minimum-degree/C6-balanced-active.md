# Every balanced six-landmark graph with an active diagonal has a strictly sparse half

Retain the nine classes of C6-boundary-half.md. Let mass(A_i)=mass(B_i)=t,
mass(X_i)=x=1/3−2t for all i. Every actual graph in this family with
1/12≤t≤1/9 has a fractional half with original unordered energy at most
197/10000. Together with the prior 199/10000 upper bound for 1/9≤t≤1/6
this gives a strict half throughout 1/12≤t≤1/6. For t<1/12 a matching
outer diagonal is impossible. This theorem needs neither maximality nor
regularity of the local graphs.

## Diagonal dichotomy and the impossibility of three active pairs

In the unequal formulation a vertex in A_i or B_i needs at least x_i
of neighbor mass from the opposite local outer part and X_i: its other
possible neighbors have mass s−t_i. If A_i–B_i has no edge, both verticals
are therefore complete. If a,b form a diagonal edge, write p for the
mass of B_i neighbors of a. The X_i neighborhoods of a and b are disjoint.
Using the degree inequality for both endpoints gives p+deg_{A_i}(b)≥x_i,
so x_i−t_i≤p≤t_i. In particular x_i>2t_i excludes a diagonal edge.
Each of the B_i-neighbors of a misses all X_i-neighbors of a, whose mass
is at least x_i−p. The total missing B_i–X_i mass is at least p(x_i−p).
For x_i≥t_i its minimum on [x_i−t_i,t_i] is t_i(x_i−t_i). The B_i–X_i
density is at most t_i/x_i, and by interchanging a and b the same holds
for the A_i–X_i density.

Every edge of a diagonal prevents each vertex u of X_i from seeing all of
its two vertical classes. For balanced masses and a cyclic edge u_i→v_{i+1},
the two cyclic potentials P⁺=t+deg_forward and −P⁻=−t−deg_backward
are nonincreasing by the degree and triangle inequalities. A tie in the
first potential forces the source u vertically complete, by equality in

    1/3 ≤ 2t + deg_forward(u) + x − deg_forward(v).

If all three diagonals had edges, every cyclic core edge would be strictly
decreasing in P⁺. A vertex with maximal P⁺ has no incoming edge and its
internal neighbors have mass at most x, contradicting its total degree at
least 1/3=2t+x with incomplete verticals. Thus at most two diagonals can
be active. This part works without assuming every missing edge is saturated.

For at most one active diagonal the two other mean vertical densities
are both 1. The bound B from C6-boundary-half.md is t/6≤1/54 on the
current interval. Its selector takes X_i, both other A classes in full
and 1/12 of each of their B classes. This is feasible for t≥1/12.

## A weighted-neighborhood half when two diagonals are active

Let r=t/x, so 1/2≤r≤1, x=1/[3(1+2r)], and t=rx. Let m be the larger of
the two active mean vertical densities; each averages the A and B
vertical densities. The dichotomy gives m≤r. Write p for the X-edge
density between the two active phases, and q_1,q_2 for their pair densities
to the inactive X phase. The three-pair inequality p+q_1+q_2≤2 follows
by sampling one vertex per phase in the triangle-free graph. The average
degree constraint in each active phase gives p+q_i≥1+2r(1−m).
Adding these constraints proves p≥4r(1−m), so

    U=1−4r(1−m)≥0,     u=1−p≤U.

Designate one active X class as the source, the other as the full class J,
and the inactive class K as the half class. Use probability masses relative
to each phase of mass x. A random source vertex has mean fraction p in
J and mean fraction q in K, where

    q ≥ 1+2r(1−m)−p = (1−U)/2+u.

If U>0 put c=(1+1/sqrt(U))/2≥1. Choose a source vertex maximizing
its K-neighbor fraction minus c times its J-nonneighbor fraction. Write
a for its J-nonneighbor fraction and k for its K-neighbor fraction.
By averaging, k≥q−cu+ca. In particular 0≤a≤u+(1−q)/c.

Take J in full, and choose mass 1/2 of K, first using neighbors of the
selected source vertex. Its J-neighbors and K-neighbors have no edges
between them. In units of x² the selected J–K edge energy is therefore at
most a/2+max(0,1/2−k). Using the preceding bound for k, this is bounded
by a convex function of a, whose two endpoint upper bounds are

    max(0,1/2−q+cu),        (u+(1−q)/c)/2.

The first is at most U/2+(c−1)u≤(c−1/2)U=sqrt(U)/2. For the second,
use q≥(1−U)/2+u and c≥1 to obtain

    (u+(1−q)/c)/2 ≤ (U+(1−U)/(2c))/2 = sqrt(U)/2.

If U=0 then p=1 and q≥1/2; one of the source vertices sees all of J and
at least half K, so the edge cost is zero by triangle-freeness.

Complete the original half with all three A classes or all three B classes,
whichever is cheaper. Each of these parities is independent. The two
choices average at most tx m from the full active X class and tx/2 from
the half inactive X class. The total mass is 3t+3x/2=1/2; the actual
unordered energy admits the first bound

    D = tx(m+1/2)+(x²/2)sqrt(1−4r(1−m)).

Alternatively, apply the neighborhood construction C from C6-boundary-half.md
to the inactive vertical and the denser active vertical, with b=1+m.
All its original capacity requirements hold for 1/12≤t≤1/9; in particular
1/6+2t≤4t. This gives

    C = t²+1/144+t max(0,1/6−2tm).

## Exact two-parameter certificate

The two displayed admissible halves suffice. The independently runnable script
verify_c6_balanced_gap.py covers the closed rectangle 1/2≤r≤1, 0≤m≤1,
discarding rectangles only when m>r throughout or U<0 throughout. To
bound D it compares the remaining nonnegative budget after the linear term
by squaring both sides using exact rational arithmetic. It bounds C by
rational interval endpoints. Every remaining rectangle certifies either
C or D≤197/10000; the complete deterministic ledger digest and number
of closed rectangles are in c6-balanced-gap-replay.json.

A perturbation to balanced masses does not in general preserve the
minimum-degree hypothesis used here. The previous perturbation bound applies
only with the earlier proof that uses class capacities and edge densities
without a degree floor. The current exact theorem concerns balanced
physical profiles satisfying the degree floor.
