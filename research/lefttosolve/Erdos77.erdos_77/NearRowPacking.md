# Bounded-edit row packing and robust witness families

2026-12-04. Written proof following AnchorCore.md, input cbca56db8ca461a54a2f6125fb34959f266a0cc0. The exact AnchorCore kernel check has passed; this additional extension is not yet kernel checked. It examines the genuine next case where old rows are changed on their designated witness cores rather than only outside them.

## 1. Exact finite edit-mask bound

Use the notation of AnchorCore.md (k>=3, N=R(k,k)-1, E size h, retained G, old row P_v, fixed red/blue witness cores S_v,T_v, lost counts a_v,b_v,t_v). Fix a nonnegative integer d. In a hypothetical (k,k)-avoiding extension, assign each new vertex whose pattern has Hamming distance <=d from any old row P_v, v in E, to one such anchor v. Each fiber of assigned vertices may now contain many distinct edited patterns.

Partition a fiber by the exact subset U of surviving S_v union T_v on which the row disagrees with P_v. Then |U|<=d, and all vertices of that subfiber still share the two common cores S_v\(E union U) and T_v\(E union U). By the verified AnchorCore finite theorem, the subfiber has at most W(1+a_v+|U intersect S_v|,1+b_v+|U intersect T_v|) vertices. Using the binomial bound in (26) and summing all possible masks, the entire fiber has cardinal at most

    F_d(t_v,k) =
      sum_(j=0..min(d,2(k-2)-t_v))
        binom(2(k-2)-t_v,j) * (2^(1+t_v+j)-1).           (28)

No assumption of identical rows, independent edge sampling, or uniform edges between masks. A row may have extra edits outside the surviving witness set; they do not increase this bound. With t_v<=19 from the high-probability k-limsup event in AnchorCore.md, for each fixed d this is <= C_d k^d for a constant C_d depending only on d. For d=0 the sharper exact bound (25) is available.

## 2. Strong anchors have at most one close row

Say a vertex v is strong for d if in EACH color its full neighborhood in C contains at least ell=2d+20 pairwise vertex-disjoint (k-2)-cliques. These are witnesses of (k-1)-cliques through v. Fix ell witnesses before sampling E. Within each color, if 20 of the witnesses meet E, choose one deleted vertex from each of those disjoint witnesses. Conditional on v in E, all 20 chosen vertices are distinct, so

    P(at least 20 witnesses lost | v in E)
      <= binom(ell,20) (k-2)^20 q^20,

where q=(h-1)/(N-1). This is valid separately for each color; no cross-color independence is assumed.

Along the k-limsup sequence of AnchorCore.md with h=R(ceil(.95k))-1, for fixed d the union bound over all deleted strong anchors and both colors is at most
    2h*binom(ell,20)*(k-2)^20*q^20
    <= 2^((-.05 L+o(1))*k) ->0.
Thus with probability 1-o(1), every strong deleted anchor has at least 2d+1 surviving pairwise disjoint witnesses in BOTH colors.

Suppose two distinct new vertices assigned to such an anchor differ from its old pattern in at most d retained positions each. Their combined disagreement set D has size at most 2d. Since the witnesses within each color are disjoint, some surviving red witness avoids D and some surviving blue witness avoids D. Both vertices are adjacent to every member of the chosen red witness in red, and to every member of the chosen blue witness in blue. Each witness has k-2 vertices. Either color of the edge between the two proposed vertices therefore gives a monochromatic K_k. This is impossible. Hence the strong anchor fiber contains at most ONE vertex, irrespective of any correlations and of the rest of the interface.

The deterministic statement in fact only needs both retained witness hypergraphs to have transversal number >2d; disjoint witness packings are a sufficient, not necessary, test. The new Lean draft formalizes disjoint-witness avoidance by an injection, the pair contradiction, and the resulting robust common-core gate.

## 3. Explicit quantitative weak-anchor bottleneck

Let W_d be the set of weak vertices (those not strong for d) of the actual critical C. On the two high-probability events above and in AnchorCore.md, any extension has at most

    h + (C_d*k^d-1)*|E intersect W_d|                     (29)

vertices lying within d edits of the deleted rows. Other proposed vertices are not counted. If a construction using only d-edit rows beats the deletion budget by a fixed fraction epsilon*h, (29) requires |E intersect W_d| >= epsilon*h/(C_d*k^d-1). Thus it needs Omega_d(h/k^d) weak anchors. If |W_d|/N=o(k^(-d)), then E[|E intersect W_d|]=h|W_d|/N and Markov gives |E intersect W_d|=o(h/k^d) with probability 1-o(1). Such a bounded-edit strategy cannot achieve any fixed relative gain. If W_d is empty and the strong-anchor survival event holds, it cannot achieve even +1. No unconditional estimate for W_d is asserted.

## 4. Weakness forces a degree threshold

If v lacks ell disjoint red (k-2)-cliques in its red neighborhood, take a maximal disjoint family of at most ell-1 and delete its union, of size <=(ell-1)(k-2). The remaining red neighborhood is red-(k-2)-clique-free by maximality, and blue-K_k-free by the original avoidance property. The verified finite Ramsey threshold gives

    deg_R(v) <= R(k-2,k)-1 + (ell-1)(k-2).                (30)

For a weak blue neighborhood the same bound holds for deg_B. Every opposite degree is at most R(k-1,k)-1, by extending any (k-1)-clique in that neighborhood through v and using Ramsey symmetry. Since their sum is N-1, ANY weak vertex implies

    N <= R(k-1,k) + R(k-2,k) - 1 + (ell-1)(k-2).          (31)

Equivalently, a diagonal threshold exceeding this sum excludes weak vertices entirely and makes all bounded-edit reuse fibers rigid for a typical separated-scale deletion. This is an exact conditional alternative involving real Ramsey numbers, not a proof of the requisite off-diagonal gap or of the diagonal limit. In particular, (31) is not claimed for arbitrary maximum-order graphs without the weak-vertex premise.

## 5. Next step

The central remaining gap is now explicit for both near-row and far-row approaches. To derive a true +1 contradiction at separated scales, one needs either a genuinely diverse far-row extension, or enough weak anchor structure to construct compatible edited rows beyond (29). The verified deterministic bounds provide rejection tests, not existence. One possible next investigation is a nontrivial census or transversal estimate for weak anchors using the mixed-pin moments; do not assume (31) is strict or that it provides convergence. No explicit limit value or whole-sequence convergence established. Independent subagents unavailable.

Verification: hosted run 47372740718 compiled all six modules, including the new AnchorCore source, with 33 total axiom audits, zero warnings/errors, exact frozen Lean/Mathlib/FC pins and no unapproved axioms. The new NearRows draft is a separate helper; its four declarations need a fresh direct compile. Probability and degree-threshold derivations are written proofs, not promoted as kernel-checked theorems. No official parent check, proof submission or upstream PR.
