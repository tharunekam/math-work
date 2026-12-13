# Exact stress rounding by geometric odd-set inequalities

w57, run w57-erdos99-20261205, 2026-12-13 UTC. Supporting research at generation 5; no change to foreground ownership. Written proof, not a new Lean acceptance or independent review. Inputs: STRESS-CONVEX-PROJECTION-COVER.md (c67bb638007647538b33178b5b6d94a6f7fb6fe1), STRESS-FRACTIONAL-MATCHING.md (8281e7759ecf8609729922fae5b9acd9c3863a76). The unrestricted root remains open.

## 1. All odd-set constraints, not just fractional matching

Use original unit pairs E and diameter pairs F, D>1, with normalized nonnegative vertexwise equilibrium weights alpha and beta. Thus sum_E alpha=sum_F beta=1 and their weighted normalized pair derivatives agree on every site velocity. The earlier projection capacity gives, for any nonempty family J of contacts,

    D sum_{e in J} alpha_e <= diam(endpoints(J)).

The earlier star capacity gives D sum_{e incident p} alpha_e <= 2 for every original site p. Both results hold for every normalized equilibrium stress, including one on a tie set; extend such a stress by zero.

Let H be ANY subgraph of the original unit-contact graph (including a restricted tie family, or any spatially selected set of contacts). Let S be a nonempty vertex subset. Write C_1,...,C_k for the connected components of H[S], including isolated vertices. Every two sites in C_i are joined by a simple path of at most |C_i|-1 edges of length exactly one, so diam(C_i)<=|C_i|-1. Apply convex projection capacity separately to the internal H-edges of each component (for an isolated vertex the sum and diameter are both zero). Then

    D sum_{e in E(H[S])} alpha_e
       <= sum_i diam(C_i) <= |S|-k <= |S|-1.             (1)

In particular x_e=D alpha_e/2, restricted to H, satisfies ALL odd-set constraints of the matching polytope, as well as nonnegativity and the degree constraints. By Edmonds' matching polytope theorem, x is a convex combination of actual matchings of H. Reference: J. Edmonds, Maximum matching and a polyhedron with 0,1-vertices, J. Res. Nat. Bur. Standards B 69 (1965), 125–130; exposition https://theory.stanford.edu/~jvondrak/MATH233B-2017/lec5.pdf .

Thus for ANY nonnegative edge rewards w_e (indeed any real rewards) there is an actual matching M in H with

    sum_{e in M} w_e >= (D/2) sum_{e in H} alpha_e w_e.  (2)

In particular nu(H)>=ceil((D/2) sum_H alpha_e), WITHOUT any triangle-free assumption. This removes the previous 4/5 rounding loss. It is simultaneous marginal rounding: there exists a distribution of matchings whose edge inclusion probabilities are exactly D alpha_e/2 on H. It does not assert one matching maximizes all possible rewards simultaneously.

## 2. Stronger geometric Tutte–Berge inequality and equality structure

There is a separate cardinality-only proof using the classical Tutte–Berge formula, which also retains a geometric correction. For any vertex deletion set Z in H, let C range over components of H-Z, including isolated vertices, and set d_C=diam(C), delta_C=|C|-1-d_C>=0. The total stress on H-edges meeting Z is bounded by 2|Z|/D from the star bound (edges wholly in Z may be double counted). On the other edges apply (1) componentwise. This gives

    D sum_H alpha_e <= 2|Z| + sum_C d_C.                (3)

Take a Tutte–Berge minimizing Z, so 2 nu(H)=2|Z|+sum_C |C|-o(H-Z), with o the number of odd-order components. If e(H-Z) is the number of EVEN-order components, rearrangement gives

    2 nu(H) >= D sum_H alpha_e + e(H-Z) + sum_C delta_C. (4)

This holds for every minimizing Z, not for arbitrary Z with nu(H) on the left. Formula (4) is stronger than the previous fractional rounding bound and retains all actual component diameters. If 2nu(H)=D sum_H alpha_e, every such Z leaves only odd-order components with d_C=|C|-1; every vertex in Z saturates the star bound on H; no positive-weight H edge has both endpoints in Z. Each non-singleton C with d_C=|C|-1 is exactly a straight unit-spaced path: choose diameter endpoints and a simple path joining them. Equality in the length bound forces |C|-1 unit steps all in one direction and visits all vertices; separation and the resulting positions exclude any additional unit edges. This is a necessary equality structure, not a claim that the stress can attain equality.

For H=E, nu(E)>=ceil(D/2). If D>=160 and H comprises contacts with midpoint outside a disk of radius D/4 around ANY center, the previous convex projection localization gives sum_H alpha>=1/2-1/D. Hence

    nu(H) >= ceil((D-2)/4) >= 79D/320.

The former bounds were 2D/5 and (D-2)/5, respectively. For general radius r with 2r+1<=D, nu(H)>=ceil((D-2r-1)/2).

## 3. Forest constraints and a test on tied sets

Equation (1) also shows the vector y_e=D alpha_e, restricted to H, belongs to the graphic matroid independent-set (forest) polytope: nonnegative with y(E(S))<=|S|-1 for every nonempty S. Indeed for any edge subset J its rank is sum(|C|-1) over its nontrivial components and the same estimate applies componentwise. This is stronger than the individual bound y_e<=1. In particular the scaled stress is representable as a distribution of forests with edge marginals y_e, by the standard matroid independence polytope theorem. This is a separate distribution from the matching distribution.

For a proposed weak first-order deformation with contact ties H and diameter ties F0, if nu(H)<D/2 then no normalized nonnegative vertexwise equilibrium stress on H,F0 can exist. The strict second-order acceleration alternative in NEUTRAL-STRESS-ACCELERATION.md therefore supplies a genuine strict shortening (or equivalently a strict normalized first-order rate gap on the tie sets supplies a large second-order correction). More generally, if some deletion set Z satisfies 2|Z|+sum_C diam(C)<D, (3) rules out every such tied stress directly, without solving any matching problem. For the full original contact family these are necessary conditions, not an independently established small matching.

The geometry of (1) uses original exact unit paths. Near-unit edges, high-denominator nonunit edges, and edges of a replacement minimizer cannot be substituted. The new results are still linear in D and no bound on the matching of a general tie family has been deduced from the quadratic-in-D nonunit near-edge matching. No unrestricted exact triangle or catalog submission follows.
