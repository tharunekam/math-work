# Genuine blue cliques with large common blue holes

Independent W16 cleanup, generation 10. The preceding BoundaryBlueHoleEnvelope.md controls arbitrary pins; BoundaryCliqueThinning.md supplies an actual blue clique in every sufficiently large induced subset of the good majority class. This continuation combines those bounds by the classical dependent random choice (DRC) argument, rather than assuming the arbitrary-pin chain consists of clique pins. The theorem below is new to this checkpoint; no novelty claim for the classical DRC method or its elementary finite lemma.

## 1. Finite DRC with an actual clique witness

Let G be a two-coloured complete graph on g>=1 vertices, with no loops in either colour, and minimum blue degree b. For Q subset G, let N_B(Q) denote its common blue neighbourhood in G. For integers 1<=k<=g, 1<=H<=g, and t>=1, there exists a set A' such that

    |A'| >= g (b/g)^t - choose(g,k) ((H-1)/g)^t,             (1)

and every k-subset Q of A' has |N_B(Q)|>=H. In particular, any blue k-clique inside A' is a genuine clique with a hole of that size.

Proof: sample t vertices independently and uniformly from G, with replacement. Let A be their common blue neighbourhood. By summing vertex indicators, E|A|=sum_v (deg_B(v)/g)^t>=g(b/g)^t. Call a k-set bad if its common blue neighbourhood has size less than H. For each bad Q, the event Q subset A has probability (|N_B(Q)|/g)^t<=((H-1)/g)^t, since blue adjacency is symmetric. If B(A) is the count of bad k-sets contained in A, then

    E B(A)=sum_{Q bad} (|N_B(Q)|/g)^t
          <= choose(g,k)((H-1)/g)^t.

Some outcome has |A|-B(A) at least the lower bound in (1). Delete one vertex from each bad k-set still contained in the current A. At most B(A) vertices are removed; deletion creates no new contained bad set. The resulting A' proves the claim. If only blue k-cliques rather than all k-sets need be good, the binomial coefficient may be replaced by the number of bad blue k-cliques, by exactly the same proof.

For an actual red-K_r/blue-K_s avoider, with 1<=k<s and H=R(r,s-k), a blue k-clique with H common blue neighbours cannot exist: its hole avoids red K_r and blue K_(s-k). Thus A' in (1) cannot have R(r,k) vertices. This gives the finite necessary inequality

    g (b/g)^t < R(r,k) + choose(g,k) ((R(r,s-k)-1)/g)^t,

whenever H<=g. This is a classical single-colour deletion/moment type bound, not a new separated-scale Ramsey recurrence; it also has a mean-degree version by convexity.

## 2. Genuine near-maximal-exponent holes at a new pin scale

Assume the arbitrary-pin polarization equality regime of BoundaryUniformDegrees.md and BoundaryCliqueThinning.md:

    N (log p)^2/p^3 -> c>0,   L/p -> lambda,   lambda+4c=1.

Use the good majority set G of those notes. Its size g~c p^3/(log p)^2, its maximum red degree D obeys (D+1)/g <= (2+o(1))log p/p, and its all-pair red codegree cap T_p~4cp holds hereditarily. The previous written triangle-thinning theorem (with Shearer's attributed triangle-free independence bound) states uniformly for induced U subset G of size h>=p^(1+delta), for each fixed delta>0,

    alpha(red[U]) >= (1/4-o(1)) sqrt(h/T_p) log(h/T_p).      (2)

All logs are natural. Fix 0<epsilon<2 and 0<gamma<epsilon/2. Set

    k=floor(gamma p log log p/log p),
    H=ceil(p^(3-epsilon)),
    t=ceil(eta k),

where 2/epsilon < eta < 1/gamma is fixed. Eventually k>=1 and H<=g. Apply (1) with b>=g-D-1.

The good-set expectation term satisfies

    g(b/g)^t >= g (log p)^(-2 eta gamma-o(1)).

Indeed log(1-(D+1)/g)>=-(2+o(1))log p/p; multiplying by t gives at worst -(2 eta gamma+o(1))log log p. The bad-set expectation tends to zero:

    log[choose(g,k)((H-1)/g)^t]
      <= k log(eg/k)+t log((H-1)/g)
      <= (2-eta epsilon+o(1)) k log p -> -infinity.

Here log(eg/k)=(2+o(1))log p and log((H-1)/g)=(-epsilon+o(1))log p. Since eta epsilon>2, the negative exponent is strict. Thus an A' exists with size h>=g (log p)^(-2 eta gamma-o(1)), absorbing the vanishing error. In particular h>=p^2 eventually. Using (2) and the monotonicity of sqrt(x) log x for x>=1,

    alpha(red[A']) >= (1/4-o(1)) p (log p)^(-eta gamma-o(1)).

This exceeds k for large p because eta gamma<1, i.e. the ratio is bounded below by a positive constant times (log p)^(1-eta gamma-o(1))/log log p, which tends to infinity. Consequently A' contains a BLUE k-clique Q, and by construction its common blue neighbourhood inside G has at least H vertices.

We have established the following actual clique statement, not merely an arbitrary pin statement:

    For each 0<epsilon<2 and each gamma<epsilon/2 with gamma>0,
    a genuine blue clique of size floor(gamma p log log p/log p)
    has at least ceil(p^(3-epsilon)) common blue neighbours in G.

Every prefix of any ordering of Q is itself a blue clique, with a common blue neighbourhood containing N_B(Q). Equivalently, if L_epsilon is the largest size of a blue clique with at least ceil(p^(3-epsilon)) common blue neighbours in G, then

    liminf L_epsilon log p/(p log log p) >= epsilon/2.

This surpasses the elementary maximum-degree greedy retention scale O(p/log p) by a log log p factor while preserving a polynomial hole of exponent arbitrarily close to three (for fixed epsilon). It uses actual graph adjacency and an actual independent-set extraction, not an arbitrary-pin greedy extension. The coefficient epsilon/2 is a lower bound from this method, not claimed sharp.

## 3. Scope and reproducibility

The clique size remains o(p), and the theorem assumes the stronger arbitrary-pin boundary hypotheses; it neither produces the required separated-scale relation for genuine Ramsey numbers nor proves either parent hole. It is a written mathematical theorem using the previously attributed Shearer input. The exact finite DRC identities, expectation bounds and explicit deletion witnesses were exhaustively tested on all labeled graphs of orders one through five, k,H=1..g and t=1,2,3. See clique-drc-replay.json and check_clique_drc.js. The integer replay is not proof of the asymptotic theorem. CliqueDRCAlgebra.lean is a finite abstract averaging and bad-set deletion draft only; no kernel acceptance until its pinned hosted run completes. No independent subagent or local pinned Lean is available in this execution.
