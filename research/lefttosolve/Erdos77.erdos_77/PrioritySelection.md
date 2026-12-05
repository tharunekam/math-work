# Shared-priority one-color selection: correlated cap improvement

Written research result (93)-(96), not a solution of Erdős 77. Work in the full residual rectangle model of JointWitnessHall and OneColorSelection. R and B are the inclusion-minimal nonempty red and blue rectangle families; opposite colors intersect in at most one pair. Paint the union H of red-clause winners blue. All red clauses are killed. Unlike (87), reuse a single iid continuous uniform [0,1] priority U_p for every occurrence of the same interface pair p. Every red A chooses its unique minimum-priority pair (ties have probability zero).

## 1. Exact conditional product (93)

Fix a blue B. For p in B define
    T_p = max_{A in R: p in A} min_{x in A minus {p}} U_x,
with max of empty family 0 and min of empty set 1. Opposite linearity means every inner variable is outside B. Consequently p is a winner in at least one red clause iff U_p < T_p, almost surely. Conditional on all priorities outside B the events p in H for p in B are independent, with probabilities T_p. Thus

    Pr(B subset H) = E[ product_{p in B} T_p ].                 (93)

It is generally WRONG to replace this by the product of E T_p. Example R={{p,x},{q,x}}, B={p,q}: both p,q win iff x is last, probability 1/3, whereas each marginal is 1/2. This is a genuine rectangle intersection pattern (one old endpoint, p and q blue-adjacent new endpoints, both red-adjacent to x). The distinction from independent per-clause selection is crucial.

All red clauses are killed deterministically, so the exact capped endpoint selector argument (90) applies with (93) in place of the independent product. For every fixed Z covering the near relation L, every S of remaining endpoints, and either orientation, actual maximum order implies
    t-|Z| <= |S| + sum_{B: V(B) disjoint S} E product_{p in B} T_p.
We may recompute priority winners after S, or use the fixed full residual distribution as stated. No singleton is silently dropped.

## 2. Graph-specific read load and moment bounds (94)-(95)

For p in B let C_p = union_{A contains p} (A minus {p}). For an outside pair x set l_B(x)=|{p in B: x in C_p}|. If d=max(1,max_x l_B(x)), then

    E product_{p in B} T_p <= product_{p in B} (E T_p^d)^(1/d).    (94)

More generally exponents r_p>=1 are allowed whenever sum_{p:x in C_p} 1/r_p <=1 for each x. Proof: integrate one independent outside coordinate at a time. Apply generalized Hölder to functions using that coordinate with exponents r_p (and the constant function 1 to fill any slack); replace each such function by its conditional L^r_p norm. Functions not depending on the coordinate pass outside the integral. Iterate; taking the same exponent for each function at every integration gives its full L^r_p norm by Fubini. This proves the finite-product inequality without an independence assertion about T_p themselves.

For actual rectangles write B=D x F, both factors blue cliques. If x=(e',w') is outside B, a red rectangle containing x and p=(e,w) must satisfy (e'=e or e'e red) AND (w'=w or w'w red). Thus
    l_B(x) <= |{e in D:e'=e or red(e',e)}| * |{w in F:w'=w or red(w',w)}|.
If x has an endpoint in a blue factor, that factor contributes at most one. If both are outside, the product is a graph-specific mixed-neighborhood read bound. This uses the prescribed old/new internal graph, not an invented assumption of disjoint competitors.

For p of red clause degree D_p>=1 and minimum red width s_p>=2, put a_p=s_p-1. By a union bound,
    Pr(T_p>u) <= min(1,sum_{A contains p}(1-u)^(|A|-1))
               <= min(1,D_p exp(-a_p u)).
Integrating the tail proves, for every positive integer r,
    ||T_p||_r <= min(1, (ln D_p+(r!)^(1/r))/a_p,
                       (D_p*r!*a_p!/(a_p+r)!)^(1/r)).           (95)
For the first nontrivial bound use stochastic domination by (ln D_p+Exp(1))/a_p, followed by Minkowski; the second uses the beta integral r integral_0^1 u^(r-1)(1-u)^a du. If D_p=0, T_p=0; if a singleton occurs, T_p=1. Either bound can be tightened by integrating the exact truncated union tail or by retaining the individual clause sizes.

A further exact overlap bound: if every red clause containing p shares m>=1 distinct competitors, T_p is at most their minimum, so ||T_p||_r <= (r!*m!/(m+r)!)^(1/r), independent of degree. More generally if H_1,...,H_j are disjoint nonempty competitor hitting sets (each A minus p meets every H_i), T_p<=min_i max_{x in H_i}U_x and its tail is at most product_i(1-u^|H_i|). This is a certificate based on overlapping red cliques, not only a raw expansion count.

## 3. Strict cap separation from all independent per-clause laws

Consider three red rectangles A_i={a,b,c_i}, i=1,2,3, with one common old endpoint and five new vertices. The new graph can have red edge ab, red edges from a,b to each c_i, and blue triangle on c_i. With k=4 these are exactly the red 4-clique crossing rectangles for that old vertex and no retained vertices. Both old and new graphs individually avoid monochromatic K4. This is a finite rectangle geometry example, NOT a maximum-order replacement.

With shared priorities, a or b can be selected only if it is the smaller of the two common priorities, so both hit marginals are <=1/2; each c_i wins its sole clause with probability 1/3. Hence uniform marginal cap 1/2 is attainable.

With independent per-clause choices under cap 1/2, each c_i has selection probability <=1/2; hence w_{i,a}+w_{i,b}>=1/2. The product of the two common-coordinate miss probabilities is
    product_i (1-w_{i,a})(1-w_{i,b}) <= (3/4)^6 = 729/4096 < 1/4.
But cap 1/2 on both requires this product >=1/4. Contradiction. This is strict improvement over the entire independent cap-feasibility region (91), not merely over its uniform weight example. It does NOT imply improvement for every joint blue-clause objective, as (93) can have positive dependence.

## 4. Exact finite probability computation (96)

Let V_B=B union (union_{p in B} C_p). Use a uniform random ordering of this finite set. For a prefix P, a next variable v in B is a winner iff there is a red A containing v with (A minus {v}) disjoint P. A next variable outside B is unrestricted. Define DP(P) to count admissible permutations of P, starting DP(empty)=1; for every v notin P satisfying the preceding condition, add DP(P) to DP(P union {v}). Then DP(V_B)/|V_B|! is exactly (93). Every order is equally likely, and once a blue variable fails its winner test later variables cannot restore it. This counts each admissible permutation once. Complexity O(2^|V_B| * |V_B| * max D_p * width) naively; only local competitors matter.

## 5. Separated-scale application and precise limitation

For all long-long red rectangles with both endpoint sizes at least lambda*k, and h,t <= exp(epsilon*k), at a fixed pair p the number of possible rectangles of sizes i,j is bounded by choose(h-1,i-1)*choose(t-1,j-1) (deduplication removes retained witness multiplicity). Hence for such a restricted red family and any fixed u in (0,1),
    Pr(T_p>u) <= sum_{i,j>=lambda*k, i+j<=k}
        exp(epsilon*k*(i+j-2)) * (1-u)^(ij-1).
If -ln(1-u)>2epsilon/lambda, the RHS is exp(-Omega(k^2)) for fixed positive lambda,epsilon and strict slack, since (i+j)/(ij)<=2/(lambda*k). For any blue rectangle B in that restricted model,
    Pr(B subset H) <= u^|B| + sum_{p in B} Pr(T_p>u).
This follows from (93) by splitting according to whether every T_p<=u. It gives a constant cap independent of the number of retained witness cliques. It only applies after the short/thin red constraints are actually discharged or charged; removing them without justification would be invalid. Likewise a bound on large blue rectangles alone does not establish an endpoint cost below t-|Z|. The missing separated-scale theorem is a joint bound on thin/singleton obstructions, read loads or shared competitor hitting-set packings sufficient to make the full capped endpoint sum less than t-|Z|. The new cap model strictly enlarges the previously accessible cap region but does not solve either parent hole.

Lean draft formalizes the deterministic priority-winner test and dependence on outside-B coordinates only; probability integration, moment inequalities, geometry example and separated-scale calculation remain written mathematics. No independent subagent capability or local Lean executable available. The pinned hosted development check is requested; no acceptance asserted until a receipt exists.
