# Exact optimization of the one-color census

This refines (87)-(89) in OneColorSelection.md. All claims here are written mathematics, not an official parent proof or a kernel receipt.

## 1. Minimal-rectangle reduction

For each color keep only inclusion-minimal nonempty crossing rectangles. Every discarded rectangle contains a minimal one of the same color, so satisfying the retained clauses satisfies the discarded clause. This equivalence survives arbitrary endpoint deletion: if a larger rectangle survives, every endpoint of the smaller one also survives. If a smaller rectangle is removed then every larger rectangle containing it is removed as well. For nonempty rectangles, inclusion is exactly inclusion of both endpoint factors. Thus this reduction can precede all endpoint-cover operations; it introduces no shortened clauses and preserves the actual full feasible lifts. It may be combined with recurrent peeling, but the literal core set need not be identical for different equivalent clause lists.

In (87), select only from inclusion-minimal red rectangles and count only minimal blue rectangles; the opposite-color intersection property is retained. Removing red supersets can only lower all q_p when the remaining selection laws are unchanged, while removing blue supersets also removes nonnegative terms. Hence the optimized bound cannot become worse than the bound on the unreduced family.

## 2. Exact capped-selector minimization (90)

Write P_B = product_{p in B} q_p, and V(B) for the union of both endpoint factors of B. For a fixed weight profile, the optimal RHS of (88) over ALL static endpoint choices f(B) in V(B) is exactly

    min_{S subset endpoints} ( |S| + sum_{B : V(B) intersect S = empty} P_B ).    (90)

Proof: For a fixed f let l_v=sum_{B:f(B)=v} P_B. The sum of min(1,l_v) equals min_S (|S| + sum_{v notin S} l_v), by minimizing independently at each endpoint. Interchange the two finite minima over f and S. For fixed S, every B meeting S can be assigned there at no additional cost; every B not meeting S contributes exactly P_B, no matter which endpoint receives it. This proves (90), not just a bound. The choice S need not be a cover of every clause.

The resulting prize-collecting endpoint cover has the integer program

    min sum_v x_v + sum_B P_B y_B
    subject to sum_{v in V(B)} x_v + y_B >= 1 for every B,
    x_v,y_B in {0,1}.

Its fractional dual is max sum_B z_B subject to sum_{B:v in V(B)} z_B <= 1 for every v and 0 <= z_B <= P_B. Fractional dual value need not equal integer optimum. Equation (90) is also a direct proof of the useful two-stage deterministic/random bound: first delete S and then pay one endpoint per remaining violated rectangle. Recomputing selection laws after S can only improve the bound if one retains the original laws on surviving red clauses, since no new red clauses occur. For actual maximum order the integer optimum of (90) must be >= max(0,t-|Z|), for all choices of the weights.

## 3. Exact convex test for attainable hit-probability caps (91)

Fix target caps alpha_p in [0,1]. Variables with alpha_p=1 are free: paint them blue deterministically and discard red clauses meeting them. This reduces feasibility of a cap certificate for the other variables to the residual red family. It suffices to treat every remaining alpha_p<1 and set b_p=-log(1-alpha_p). An all-constrained singleton makes feasibility impossible. Assume all remaining red clauses have size >=2.

For each remaining red clause A select one p with probabilities w_{A,p}>=0, sum_{p in A}w_{A,p}=1. By (87)'s marginal formula, the exact condition q_p<=alpha_p is equivalent to

    sum_{A:p in A} -log(1-w_{A,p}) <= b_p.                         (91)

This is a convex feasibility system in w (interpret -log(0)=+infinity). The selected free variables need not arise from choices; adding them deterministically does not change the disjoint-independent-choice argument for the remaining variables. Any blue rectangle containing free variables simply has their probability factors equal to one.

A simpler sufficient condition is the capacitated flow test with demands one at each red clause and capacity alpha_p at each constrained variable, since q_p<=sum_A w_{A,p}. The exact necessary flow test uses capacities b_p, since (91) implies sum_A w_{A,p}<=b_p by -log(1-x)>=x. For either capacity vector lambda, a feasible fractional assignment exists iff every subset C of red clauses satisfies |C|<=sum_{p in union C}lambda_p, by max-flow/min-cut. These two flow tests bracket, but do not characterize, the convex test.

There is an exact separation certificate for (91). For strictly positive endpoint weights y_p (here weights on INTERFACE VARIABLES), define

    phi_A(y) = min_{w>=0, sum w=1} sum_{p in A} y_p [-log(1-w_p)].

The feasible set of resource budgets is convex and upward closed: convex combinations of laws obey Jensen, and budget coordinates can be increased. It is closed in finite real space because a convergent bounded sequence of budgets bounds each -log term, keeps all w bounded away from one, and the finite product of simplices is compact. It is nonempty because every clause has width at least two. Separation of an exterior budget gives a nonzero nonnegative y with strict inequality; nonnegativity follows from upward closure. Perturbing y by a sufficiently small positive constant vector preserves strict separation because all resource coordinates are nonnegative and b is finite. The minimum of the weighted resources is separable over A. Consequently (91) is feasible iff

    sum_A phi_A(y) <= sum_p y_p b_p for every strictly positive y.  (92)

For y>0 the per-clause optimizer is explicit: w_p=max(0,1-y_p/eta), where eta is uniquely determined by sum_{p in A} max(0,1-y_p/eta)=1. Existence and uniqueness follow from continuity and strict increase from zero to |A| as eta grows beyond min y. The derivative y_p/(1-w_p) equals eta on positive coordinates and is at least eta on zero coordinates; convexity and the simplex constraint prove global optimality. This supplies a checkable family of dual certificates for an actual infeasible cap profile.

Concrete strict example: two red clauses {a,b} and {b,c}. If every marginal is at most alpha then the probabilities of selecting a and c are both <=alpha, hence q_b>=1-alpha^2. The optimal common cap solves alpha=1-alpha^2, namely (sqrt(5)-1)/2, attained by choosing a and c each with that probability. The simple sufficient uniform flow capacity is 2/3 (all red clauses demand 2 over 3 variables), and necessary log capacity test gives alpha>=1-exp(-2/3). Thus neither linear test alone gives exact cap feasibility. This example concerns the finite clause model, not a Ramsey extremizer.

## 4. Separated-scale target and limitation

Combine (90) with (91) or its sufficient flow condition. For an actual maximum-order replacement it would suffice to construct caps alpha such that a feasible choice law exists and

    min_S (|S| + sum_{B disjoint from S} product_{p in B} alpha_p) < t-|Z|.

The cap feasibility constraints are now exact convex constraints; only cap design and prize-collecting endpoint choice remain. However no graph-specific separated-scale cap profile is established. The red minimal-clause expansion condition may fail badly; singleton constraints must be included, and the previous finite Paley tests are not asymptotic evidence. This reduction does not establish convergence or an answer value.
