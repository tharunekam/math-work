# Heavy repeated directions: a quadratic gluing loss and an isolated-rectangle quotient

Continuation of 2035850307f3d8e7bbde6911c8e549e796d7fdff and 018785000056a8facbfbe3a9ceb228c912e4ced1. Keep their notation B,C,b,c,X_s,m_s,J,p_a,q_a,R_0,R_*,S,kappa,d_inter. All vector spaces and matrices are over F_2. This is internal mathematical research, not a solution or an external novelty claim.

## 1. Random-order bound for the full comparison matrix

Let T_a be the set of distinct sum blocks containing an occurrence of direction a. For any order of B+C, let G_s^* be the graph on X_s whose edge of direction a is present iff some block t in T_a is later than s. Let G_s^0 be the graph with the same rule restricted to t=s+a. Write r_s^*,r_s^0 for their binary incidence ranks. Then
    rank R_* >= sum_s r_s^*,    rank R_0 >= sum_s r_s^0,    r_s^* >= r_s^0. (1)
Indeed each active edge in s has a comparison row with its incidence as s-block projection, no earlier support, and only one other, later block of support. For each s choose rows whose projections are an incidence basis of G_s^*. Their union is independent by the earliest nonzero block. The rectangle case is identical. The prior random-order argument for R_0 gives E r_s^0 >= m_s-1-L(m_s), with L(1)=0, L(2)=1/2, L(m)=3/4+sum_{i=4}^m 1/i for m>=3.

Call a direction heavy if p_a q_a>1. Then |T_a|>=2 max(p_a,q_a)>=4: fix one pair in one slice and translate all endpoints of parallel pairs in the other by either fixed endpoint. They give distinct sum blocks, each with a direction-a occurrence.

Let H be the number of blocks with 2<=m_s<=4 containing at least one heavy direction edge. For each such s choose one such edge {x,y} with a=x+y, and choose t in T_a outside {s,s+a}. Let D_s={s+u+v:u,v in X_s,u!=v}; its size d is at most 6. Take the event that t is later than s and every member of D_s other than t is earlier than s. If t belongs to D_s, this event has probability 1/[d(d+1)] in the relative order on D_s union {s}; otherwise it has probability 1/[(d+1)(d+2)]. In either case it is at least 1/56. On the event G_s^0 is either empty or the matching of direction s+t, which is not a. G_s^* contains the chosen edge of direction a. The latter increases incidence rank: its endpoints lie in distinct matching components, since distinct binary directions cannot connect the same two vertices. Equivalently the indicator of the matching component of x annihilates every matching incidence and not e_x+e_y. Thus E(r_s^*-r_s^0)>=1/56 for each such s. For all other s the difference is nonnegative.

Taking expectations in (1) gives the unconditional strengthened bound
    S-rank R_* <= sum_s L(m_s) - H/56.                    (2)
Let n1 count singleton blocks and T_large=sum_{m_s>=5}m_s. As L(m)<=m/4 and L(m)<=6m/25 for m>=5,
    S-rank R_* <= bc/4 - n1/4 - T_large/100 - H/56.       (3)
Using the exact gluing recursion, this is also a bound on delta_A-delta_B-delta_C after subtracting |J|-d_inter and kappa.

Let U count grid cells (x,y) belonging to a block containing a heavy edge (including cells not incident to the heavy edge). Then U<=4H+T_large, so (3) implies
    delta_A-delta_B-delta_C
       <= bc/4 - n1/4 - U/224 - (|J|-d_inter) - kappa.   (4)
The more informative bound (3) retains the separate large-block and small-heavy-block costs. In particular any sequence attaining the leading 1/4 coefficient must have o(bc) cells in singleton blocks, in blocks of size at least five, and in any block containing a repeated shared direction. This is a cell-mass statement, not a claim that the total number of heavy directions is subquadratic. Unlike the marginal bound (which is at most linear), it gives a uniform quadratic loss in gluing whenever a positive fraction of the grid lies in heavy blocks. It does not by itself bound rank R_*-rank R_0 by that loss; the latter requires a separate quotient.

An additional weighted bound follows by choosing an anchor vertex in each block. The star is a forest, so r_s^* is at least the number of its edges with another later occurrence. The probability no other block of direction a is later is 1/|T_a|. Average over all m_s choices of anchor:
    S-rank R_* <= sum_s min{L(m_s), (2/m_s) sum_{edges {x,y} in X_s} 1/|T_{x+y}|}.
For each s the heavy-block correction in (2) may also be included in the minimum. This can be much smaller when every shared direction in a block is very heavy.

## 2. A direct quotient of the rectangle kernel

Call a rectangle isolated if both its sum blocks have size exactly two. Such blocks are used by no other rectangle: their clique has a single edge. For each a let r_a be the number of isolated rectangles of direction a, and P_a=p_a q_a the total number of rectangles of that direction. Form the linear map pi from grid row vectors to F_2^{isolated rectangles} by evaluating the parity of the two selected grid coordinates, one in each of the two blocks of every isolated rectangle. Each isolated occurrence incidence maps to its rectangle's coordinate unit; all other occurrences map to zero. Every rectangle row is in ker pi, since its two incidences either map to the same unit or both vanish. The comparison rows for each a have image all differences of the occurrence images, and distinct directions have disjoint output coordinates. If r_a=P_a>0 the image is the even-weight subspace on r_a coordinates, dimension r_a-1. If r_a<P_a the zero image also occurs, and the image is the full r_a-dimensional space. Consequently
    rank R_* - rank R_0 >= sum_{a:r_a>0} (r_a - 1_{r_a=P_a}). (5)
In particular it is at least half the number of isolated rectangles of heavy direction (for r_a=P_a>=2, r_a-1>=r_a/2). This really is a quotient of row(R_*)/row(R_0), not just an improvement of the upper bound on S-rank R_*. No independence with the marginal quotient is assumed.

## 3. Exact two- and three-fiber regimes

If all m_s<=2, let N2 count size-two blocks. There is one independent incidence vector per size-two block; the rectangle rows are disjoint pairs of these basis vectors. The full comparisons for a span the even-weight subspace on the 2P_a distinct occurrences, again in disjoint block coordinates. Hence
    rank R_0=N2/2, rank R_*=N2-|J|,
    rank R_*-rank R_0=N2/2-|J|=sum_a(P_a-1),
    S-rank R_*=|J|.
There are no shared represented planes (a plane would give a triangle in some X_s). Thus kappa=0, and the gluing increment is exactly d_inter. This applies to arbitrary repeated directions, without any Sidon condition.

The quotient loss can attain bc/4-1. Take B and C to be full two-point fibers along one line <a>, over two quotient sets whose difference spans intersect trivially (e.g. independent linear spaces). Every sum block has size two; J={a}, all bc/4 rectangles have that direction, and the comparison rank excess is bc/4-1. The leading coefficient is sharp for this regime because rank R_*-rank R_0<=N2/2<=bc/4.

If all m_s<=3, build the multigraph on sum blocks with one edge per rectangle joining its two alignments. An element of the kernel of the map taking rectangle coefficients to rectangle rows is exactly an edge selection whose local selected edges on each X_s have even incidence. For m_s=2 the selection must be empty, and for m_s=3 it must be empty or all three local edges. Thus every connected component touching a size-two block must be zero, whereas a component entirely of size-three blocks has one free common bit. Singleton blocks have no edges and do not contribute. If c3 counts the edge-containing connected components consisting exclusively of size-three blocks, then
    rank R_0 = sum_a P_a - c3.
The exact earlier formula rank R_*=S-|J|+rank D_I now yields an exact comparison excess in this regime too. Higher local clique cycle dimensions (m>=4) are the remaining general quotient problem.

## Verification and status

The deterministic exact BigInt audit was executed twice using the same JavaScript function body, with identical results. It constructs the full matrices, checks the isolated projection rank independently, checks the matching separation and random-order block rank, tests the strengthened inequalities with exact integer-scaled rational arithmetic, and verifies both exact small-fiber formulas and the sharp shared-line examples. The audit is finite corroboration, not the proof of the general theorem. The Lean source contains candidate local separation and numerical lemmas only; it is not yet kernel-verified. This is not the canonical root checker. The root remains open. Next: study the cycle-space kernel for m=4 blocks and whether asymptotically extremal gluing configurations at many binary split levels can coexist.
