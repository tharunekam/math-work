# Joint singleton and minimum-multiplicity repairs

Retain the shared-priority construction at d8a91c3b738f9bd137f732668da55f6a07974907. For a parent with no singleton, choose the lowest-priority child among the cheapest deletion children (those deleting a coordinate of minimum multiplicity). Priorities are shared with the singleton repairs, independent of the initial Bernoulli selections.

For a fixed rank-r child a of support s and t singleton coordinates, any no-singleton parent that can repair to a is a+e_i with a_i>0 and a_i+1 <= all other positive coordinates of a. There is at most one such i (it is a unique strict minimum), and t is 0 or 1. Every eligible parent's noncentral deletion family is disjoint from those of all other parents a+e_j: min(a+e_i,a+e_j)=a, and a common rank-r child would have to equal a.

Condition on a being initially unselected and on y=1-priority(a). For singleton parents the probability of no repair to a is S_t(y)=(1-v_t y^t)^m, where m=q-s and v_t=(1-p_s)^t(1-p_{s+1})^(s-t). For an eligible no-singleton parent, the conditional probability of repair to a is (1-p_s)^(s-1)y^h, where h is the number of other tied cheapest deletion children. Conditional independence follows from disjoint noncentral families. Thus the additional repair probability is (1-p_s)^s times integral_0^1 y^h S_t(y) dy. Because y^h increases and S_t(y) decreases, their covariance is nonpositive (integrate (f(x)-f(y))(g(x)-g(y))<=0 over the unit square). This is at most (1-p_s)^s * integral S_t/(h+1). For each no-singleton parent its h+1 tied children all have the same s,t and multinomial weight; summing the upper bound cancels h+1.

If a parent has minimum multiplicity 2, its cheapest deletion child has t=1; otherwise t=0. With n=r+1, T_j(s,n) the number of words on s prescribed labels using every label at least j times, put H2_s=2*C(q,s)*(T_2(s,n)-T_3(s,n)) and H3_s=C(q,s)*(3*T_3(s,n)+sum_{j=4}^n T_j(s,n)). Then the previous shared-priority estimator's no-singleton contribution H_s*(1-p_s)^s/n is replaced by

(1-p_s)^s [ H2_s A1 + H3_s A0 ] / n,

where A0=(1-v_0)^m and A1=(sum_{j=0}^m (1-v_1)^j)/(m+1). The latter equality follows by integrating (1-v_1 y)^m (also at v_1=0). Both factors are at most one, so the bound can never worsen at fixed probabilities. Divide all word masses by q^r. The construction is finite and averaging proves existence. Joining floor((k-1)/r) equally weighted copies extends a simplex deficit to every k>r, divided by floor((k-1)/r)^(r-1).

The replay checks coefficients and eligible-parent uniqueness and all relevant noncentral families independently by labelled enumeration for r=3..8. It reproduces the previous bounds exactly, tests overlap alone, then makes five approximate coordinate sweeps on the thousandth probability grid and evaluates the chosen probabilities conservatively with BigInt. Singleton repair uses eight-bin Jensen upper bounds; A0,A1 use upward-rounded survival powers and the non-singleton contribution is rounded upward. Final lower bounds are rounded down. No optimum, literature priority, Lean verdict, or explicit large missing set is claimed.

|r|previous /1e9|overlap only /1e9|reoptimized /1e9|
|---:|---:|---:|---:|
|14|702691186|702748570|710259468|
|16|724876109|724896885|729990125|
|20|759692540|759695383|762775755|
|24|785887373|785887765|788350692|
|32|822955332|822955340|824585765|
|40|848109568|848109568|849227936|
|50|870236001|870236001|870972306|
|64|891489034|891489034|891910114|
|100|922359597|922359597|922477778|
|128|935845156|935845156|935907650|
