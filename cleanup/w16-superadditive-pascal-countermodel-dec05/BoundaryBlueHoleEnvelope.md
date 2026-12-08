# Nested blue-hole envelope at the arbitrary-pin boundary

Independent W16 cleanup, generation 8. This extends the graph-specific arbitrary-pin results in BoundaryUniformDegrees.md and BoundaryMesoscopicMixing.md. No genuine Ramsey parent solution is claimed.

## Exact hereditary extension incidence

Let G be any vertex subset of a complete red/blue graph, of size g, with maximum internal red degree D. Suppose every p-set has at most C common blue neighbors outside itself (the previous boundary has C=p+1). Assume 1<=p<=g. For any pin set Q subset G of size k<=p, let U be its common blue neighborhood inside G (disjoint from Q). For an arbitrary extension pool X subset G minus Q with K=|X|>=r=p-k, put b_w=|N_B(w) intersect X| for w in U. Then

    sum_{w in U} choose(b_w,r)
      = sum_{Y subset X, |Y|=r} |U intersect N_B(Y)|
      <= C choose(K,r).                                      (1)

The equality double counts pairs (w,Y) with all edges from w to Y blue. By the absence of loops, w never belongs to Y. Thus every w on the right lies outside Q union Y and is blue to all its p distinct pins, proving the cap. This works even when U and X overlap, and does not assume that the pins are monochromatic.

If r>=1 and |U|=h>C, let a_w=K-b_w count missing blue incidences, including a possible self. The product formula gives choose(b_w,r)/choose(K,r) >= max(0,1-a_w/(K-r+1))^r, including the case b_w<r where the right side vanishes. Jensen applied to the convex truncated power gives the explicit hereditary necessary density

    (1/h) sum_{w in U} a_w
       >= (K-r+1) [1-(C/h)^(1/r)].                            (2)

In particular take X=U, whenever h>=r. The induced red degree average in U, plus 1 for the missing self, must obey (2). The same inequality applies to any arbitrary pool X, so an unusually large blue hole cannot simultaneously have insufficient red incidence to an entire extension pool.

## A uniform finite envelope and a nested witness chain

With X=G minus Q, K=g-k, every w in U has at least K-1-D blue neighbors in X, since all k removed vertices were blue neighbors and the only non-edge apart from red edges is the self. With the convention choose(n,r)=0 for n<r, (1) implies

    |U| choose(g-k-1-D,p-k) <= C choose(g-k,p-k).              (3)

If g-p>D, put z=(D+1)/(g-p+1)<1. By the same product formula,

    |U| <= C (1-z)^(-(p-k)).                                 (4)

(The k=p case is the cap itself, even without g-p>D.) This is uniform over all initial pin choices.

There is also a nested chain Q_0 subset ... subset Q_p with |Q_k|=k and

    |N_B(Q_k) intersect G| >= g (1-z)^k.                       (5)

Indeed with U=N_B(Q_k) intersect G, summing its blue incidences over all g-k eligible next pins gives at least |U|(g-k-1-D). The maximum next-pin choice therefore retains at least a fraction 1-(D+1)/(g-k), which is >=1-z for k<p. Repeat greedily, starting from U=G. The selected pins need not be a blue clique. Equations (4) and (5) hold for the SAME chain at all levels.

## Matching logarithmic exponent at polarization equality

Apply this to the common good set G from the previous uniform-degree theorem, with g=M-O(p log p), at N(log p)^2/p^3 -> c>0, L/p -> lambda, lambda+4c=1. The previous argument establishes uniformly on G that internal red degrees into A are (1+o(1))d, d~sqrt((p-L)M). Thus D<= (1+o(1))d for the induced graph on G; also g~M~c p^3/(log p)^2. It follows that z<= (2+o(1)) log p/p and z=o(1). All statements here are uniform in the integer k, 0<=k<=p.

Let H_k=max_{Q subset G, |Q|=k}|N_B(Q) intersect G|. Bounds (4) and (5), with C=p+1, give

    log H_k / log p = 3 - 2k/p + o(1)                       (6)

uniformly in k: the lower bound follows from log g/log p=3+o(1) and k log(1-z)>=-(2+o(1))(k/p)log p; the upper follows from log(p+1)/log p=1+o(1) and -(p-k)log(1-z)<=(2+o(1))(1-k/p)log p. Both bounds also hold along one nested chain constructed above, since (4) is universal and (5) holds for that chain. In particular a maximum-size graph at equality has a nested hierarchy of actual blue common-neighborhoods with exponents descending linearly from 3 to 1, and no k-pin hole can have larger logarithmic exponent. This strengthens the preceding one-sided mixing result by giving a uniform high-order cap, including the endpoint k=p, without an estimate only for linear-sized subsets.

It does NOT resolve the leading constant of F(p), does not show two p-sized sets mix, and crucially does not supply a nested monochromatic clique: the greedy next pin is allowed anywhere outside Q, not just inside U. Requiring it in U changes the lower-bound argument. No result about convergence or value of the actual diagonal Ramsey roots is asserted. Both exact parent holes remain open.

## Evidence

The exact integer JavaScript replay exhausts all labeled two-color complete graphs of orders 2 through 6, every p from 1 through g, and every eligible initial Q. It checks the finite extension cap and binomial lower bound against the actual maximum C, and checks the greedy chain retention and iterated integer power inequality. For orders through 5 it also checks the double-counting identity and cap for EVERY eligible extension pool X. No sampling assumption is used in the tests. The general proof is mathematical, not inferred from finite data. BlueHoleIncidence.lean is a separate draft for two finite abstract incidence and iteration lemmas; until its pinned workflow succeeds there is no Lean acceptance for these new statements. The asymptotic part is written only.
