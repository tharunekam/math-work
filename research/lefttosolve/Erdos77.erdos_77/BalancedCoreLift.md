# Balanced and lopsided interface-core certificates

2026-12-04. Written mathematical proofs continuing the exact maximum-order jointly avoiding replacement model of InterfaceCore.md. This is not a parent theorem or a new Lean receipt. The two gates below are deterministic and probabilistic, respectively; both are applied only to the deduplicated recurrent rectangle core. Write t=|W| and delta=t-nu(L).

## 1. Balanced coloring of a bipartite core

Every finite simple bipartite graph Q admits a red/blue coloring of its edges such that each vertex has color-degree difference at most one. Proof: at each original vertex pair its incident edges arbitrarily, leaving at most one unpaired edge. The auxiliary graph on original edges has an edge between each paired pair. It has maximum degree two, since an original edge has just two endpoints. Its cycles correspond to closed trails of original edges, traversing alternate endpoints, and have even length by bipartiteness. Alternate red/blue along each path and cycle of the auxiliary graph. Every paired incidence has one edge of each color, so each original vertex has red and blue degrees at most ceil(deg_Q(v)/2).

Take the fixed point P* of (47), and any endpoint set Z. Let Q be its restriction to endpoints outside Z. Use any balanced coloring of Q, assign arbitrary colors on P*\\Q, and use the eliminating colors outside P* as in InterfaceCore. Every monochromatic L-free witness avoiding Z has rectangle D x B contained in Q, and for each of its pairs p=(e,w) in color c,

    |D| <= d_c(w),    |B| <= d_c(e).

Let r_c(p) be the largest c-clique in the common retained c-neighborhood of e and w (zero allowed). Necessarily

    k <= r_c(p)+d_c(e)+d_c(w)
      <= r_c(p)+ceil(deg_Q(e)/2)+ceil(deg_Q(w)/2).                (52)

This sharpens the uncolored degree bound (50) for realized witnesses, and controls higher endpoint terms without counting the retained cliques.

Define H to be the set of colored core pairs outside Z satisfying the first inequality in (52) for their assigned color. Choose a witness pair in L when available, otherwise incident with Z when possible, otherwise in H. The selected-witness Hall theorem gives

    delta <= |Z|+nu(H).                                           (53)

Indeed at most nu(L) matching edges belong to L, at most |Z| further edges meet Z, and the rest form a matching in H. This holds for EVERY balanced coloring, and more generally for every arbitrary coloring of Q with its actual color degrees. The balanced construction gives a deterministic test requiring only the common-neighborhood clique caps and the interface graph.

## 2. Exact degree-constrained lift by flow

Prescribe an exact red degree a_v between zero and deg_Q(v) for every endpoint v. For p=(e,w) outside a designated exceptional relation M subset Q, red is safe when r_red(p)+a_e+a_w<k, and blue is safe when r_blue(p)+(deg_Q(e)-a_e)+(deg_Q(w)-a_w)<k. If both unsafe, the pair must lie in M. Otherwise require one of its safe colors. Pairs in M are unrestricted. Then any L-free witness avoiding Z has a crossing pair in M (in fact all its pairs must be in M), so a feasible coloring forces

    delta <= |Z|+nu(M).                                           (54)

The coloring feasibility test is an exact finite bipartite flow, not a heuristic. Let F_R and F_B be the forced red and blue edges, O=Q\\(F_R union F_B), and b_v=a_v-deg_{F_R}(v). Require b_v>=0 and equal sums over the two sides. A red subgraph of O with degrees b exists iff for every A subset E\\Z and B subset W\\Z,

    sum_(e in A) b_e - sum_(w in B) b_w
        <= |O intersect (A x ((W\\Z)\\B))|.                     (55)

This follows from the source-to-E capacities b_e, optional E-to-W edge capacities 1, and W-to-sink capacities b_w. The stated cuts are exactly all source-side cuts, and integral capacities yield an integral maximum flow. Color that red subgraph plus F_R red, the rest blue. This supplies an explicit contradiction certificate if the right side of (54) is below delta and a safe flow exists. We have not shown such a flow for the asymptotic construction; even the cap computation can be difficult.

## 3. Exact degree-two parity gate for singleton clauses

If Q has maximum degree at most two, each nonempty component is a path or an even cycle. Alternate colors on its edges. All nonsingleton rectangles D x B have two adjacent edges and cannot be monochromatic. The only possible L-free witness disjoint from Z therefore has |D|=|B|=1. This directly handles the outstanding i=j=1 term of (46) without counting any of its retained cores.

For each component C and its two possible alternating phases i=0,1, let H_C^i be the set of its edges p such that the singleton rectangle {p} belongs to the candidate family of the color assigned to p in that phase. Then (53), with the stronger singleton definition of H, gives

    delta <= |Z| + sum_C min(nu(H_C^0),nu(H_C^1)).                 (56)

Choose a minimizing phase independently in each component. The H components are vertex-disjoint, hence their matching numbers add. In particular if no singleton clause survives one phase in each component and |Z|<delta, no jointly avoiding replacement can exist. This is a strictly stronger upper test than the uncolored core matching bound in some actual finite examples.

The companion parity test uses the exact candidate enumeration and core function from interface_core_test.py. It tries every prefix of the copy matching L on each deletion set and takes Z to be all core endpoints of degree >2. It verifies the graph coloring, every remaining monochromatic rectangle is a singleton danger pair, and (56). All 105 C5 and 170 Paley17 cases pass. The core-only matching bound is strictly reduced in 17 cases of each graph, including 10 without trimming in each graph.

Example without trimming: E=(0,1), L={(0,copy(0))}. On both C5 and Paley17, P* has three pairs, a path of length three, and nu(P*)=2. The optimal alternating phase leaves only (1,copy(1)) dangerous. Its matching number is 1, exactly the required deficit. Thus the new test is genuinely stronger than (48) alone, but it does not contradict a known valid replacement.

Exact parity_test source SHA-256 30458167c9b37613d610171b12a3ad919d749531896d22ac3a1e59a75ae0dd01, log SHA-256 e099fad7c389466a2bf7587185a6a3902d1fc46608919f36ae232acb2800dbc9. Exit code 0. The first two output lines come from importing the prior enumeration script, as intended.

## 4. Bipartite lopsided dependency and a long-clause matching gate

There is additional structure in the compressed candidate families: any red rectangle and any blue rectangle intersect in at most one interface variable. Indeed their old endpoint sets are respectively a red and a blue clique in the same prescribed old graph, hence intersect in at most one vertex; their new endpoint sets satisfy the same property in the prescribed new graph. Their rectangle intersection has size at most 1*1.

For each color c and candidate rectangle A in the restricted core family (after removing any specified exceptional pair set M and clauses touching M), let E_(c,A) be the event that every pair in A receives color c in an independent random coloring. The graph connecting opposite-color events with intersecting rectangles is a lopsided dependency graph. For a fixed event E_(c,A), couple an unconditional coloring with one obtained by forcing all A to c. Every non-neighbor event that occurred before forcing still occurs afterward: it is either disjoint from A or has the same color. Thus the probability of avoiding any set of non-neighbors conditional on E_(c,A) is no larger than unconditionally. Bayes gives the required lopsided conditional bound P(E_(c,A)|avoid nonneighbors)<=P(E_(c,A)) whenever the conditioning has positive probability. Events of probability zero need no conditioning.

Choose a_c(p) in (0,1) for each variable and define

    x_(c,A) = product_(p in A) a_c(p),
    z_c(p) = a_c(p) product_(B opposite-color, p in B) (1-x_(opp,B)).

If z_red(p)+z_blue(p)>=1 for every variable, choose independent color probabilities p_c(p)<=z_c(p), p_red+p_blue=1. Then

    P(E_(c,A)) <= product_(p in A) z_c(p)
      = x_(c,A) product_(B opposite-color, A intersect B nonempty)
                     (1-x_(opp,B)).                             (57)

The equality uses the at-most-one-variable overlap just proved. The lopsided local lemma gives an assignment avoiding all these restricted clauses. For completeness, its needed implication follows by induction on the size of a conditioning set S: to bound P(E_i|avoid S), split S into neighbors T and nonneighbors U. If T empty use the lopsided bound. Otherwise bound the numerator by P(E_i|avoid U)<=P(E_i) and the denominator P(avoid T|avoid U) below by product_(j in T)(1-x_j), using the induction bound on each preceding conditioning set (strictly smaller than S). This yields <=x_i by (57). The same successive bounds prove all conditioning probabilities positive and finally P(avoid all)>0. The eliminating colors outside the core can be kept; clauses touching M are allowed to survive, and every remaining L-free realized witness meets M or Z. Thus (54) applies to this certificate as well.

A uniform useful sufficient condition: suppose every restricted rectangle has at least s>=2 pairs and every pair occurs in at most D rectangles of each color. Choose a_c(p)=a constant a in (1/2,1). Then z_c(p)>=a(1-a^s)^D. It suffices that

    2a(1-a^s)^D >= 1.                                            (58)

Taking a=(1+1/s)/2 gives the admissible threshold
    D <= log(1+1/s)/[-log(1-((1+1/s)/2)^s)]
      = (1+o(1)) 2^s/(e s)
as s tends to infinity. This is a clause-load gate, not a raw clique-count bound.

Equivalently, in a critical replacement start from P*, designate M containing a pair from every rectangle of size <s and all pairs whose original per-color clause load exceeds a D satisfying (58). Remove clauses meeting M. The residual obeys the sufficient condition, so delta<=|Z|+nu(M). This supplies a matching of short-clause or overloaded pairs (or near/trimmed pairs), rather than merely existence of one overloaded variable. The short-clause hitting set can be chosen arbitrarily; no disjointness of retained supports is assumed.

## 5. Remaining asymptotic obstruction

These two methods supply different upper certificates for the recurrent core: sparse components and degree-constrained coloring can kill high-order clauses deterministically, and the lopsided criterion can kill a large family of long clauses without estimating its retained-clique multiplicity. The precise remaining task is a uniform bound on the exceptional matching number for the proposed far-row constructions. Neither the flow feasibility nor the local clause-load threshold is known at separated Ramsey scales; an arbitrary recurrent core can be dense, and degree-two trimming may cost more than delta. No claim of convergence, explicit limit value, or upstream acceptance. The new mathematical proofs are written; the separate InterfaceCore draft is undergoing its pinned recheck.
