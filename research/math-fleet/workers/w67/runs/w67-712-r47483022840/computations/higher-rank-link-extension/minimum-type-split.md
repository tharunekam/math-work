# Minimum-type splitting at arbitrary base orders

This extends matched-split-multiplicities.md. It removes the previous divisibility requirement on the number of base colours, while keeping the same single-repeat contribution. It is a mathematical construction and lower bound, not an exact density or an official Lean verdict.

Fix k>r>=4, n>=r, a,b>=2 with a+b=r. Orient M=floor(n/2) disjoint pairs of base colours. For s=a or b put p_s=r-s and q_s=k-s-1. Write n-2=q_s h_s+c_s, 0<=c_s<q_s. Let x_s be the q_s-vector with c_s entries h_s+1 and the remaining entries h_s. There are l_s=q_s-c_s minimum-size entries. Let E_p(x) denote the elementary symmetric polynomial of degree p (E_0=1). Define P_s=E_{p_s}(x_s+e_j) for any minimum-size index j. The choice of j does not change the value, and this is the balanced complete q_s-partite p_s-graph count on n-1 vertices.

For s=a,b use B_s=P_s (once if equal), and use B_s=e(n-1,r-s,k-s) for the other s in [2,r-2], as before.

## Exact count without divisibility of n-2

For a designated source i and partner j, label all clones of each of the n-2 other base colours by one type, with group sizes x_s. Split the t partner clones equally among the l_s minimum-size types; assume t divisible by l_a and l_b. All nondesignated sources use ordinary balanced multipartite or extremal lower-rank links as before.

Companion sets with p_s distinct colours and distinct types, avoiding the partner, number t^p_s E_{p_s}(x_s). Those using the partner have exactly one partner clone. Each of its t possible clones lies in a minimum-size type u and contributes t^(p_s-1) E_{p_s-1}(x_s with coordinate u deleted). Deleting any minimum coordinate gives the same polynomial, so these sets number t^p_s E_{p_s-1}(x_s without j). The sum is exactly P_s t^p_s, by the identity

    E_p(x+e_j) = E_p(x)+E_{p-1}(x without j).

Thus the single-repeat count is identical to that of the balanced ordinary link at EVERY base order, not just n-2 divisible by q_s. No approximation or asymptotic count is used here.

The admitted two-repeat edges require a distinct split types at one endpoint and b distinct split types at the other, so their exact contribution is

    M choose(l_b,a) choose(l_a,b) (t/l_b)^a (t/l_a)^b.

If l_b<a or l_a<b this term is zero, but the ordinary contribution is still preserved. All-distinct and internal edges are unchanged. The full-fibre clique exclusion from matched-split-multiplicities.md applies verbatim: the number of physical types is still q_s, not l_s. Every p_s-subset of the remaining clique vertices must be type-injective in a designated link. There are k-s=q_s+1 remaining vertices, and p_s>=2, a contradiction. Other patterns are excluded as in the earlier proof.

Consequently the finite family has exactly

    t^r e(n,r,k) + n e(t,r,k)
      + n sum_{s=2}^{r-2} choose(t,s) t^(r-s) B_s
      + M choose(l_b,a) choose(l_a,b) (t/l_b)^a (t/l_a)^b

edges. In particular this is a lower bound on e(nt,r,k).

Letting t tend to infinity along the required multiples and using the existing density convergence yields

    (n^r-n)d(k,r) >= r! e(n,r,k)
       + n sum_{s=2}^{r-2} (r!/s!) B_s
       + M r! choose(l_b,a) choose(l_a,b)/(l_b^a l_a^b).

The additional term is positive exactly when both split pools have enough types and M>0. For p_s>=3 the ordinary multipartite count P_s is not asserted to be an optimal lower-rank link.

## Rank four

Here a=b=2, q=k-3, l=q-((n-2) mod q), and the balanced link count is the exact Turan graph number T_q(n-1). Hence

    (n^4-n)d(k,4) >= 24 e(n,4,k)+12 n T_q(n-1)
                                  + 6 floor(n/2)(l-1)^2/l^2.

It improves the earlier optimal single-repeat-link bound whenever q does not divide n-1 (equivalently l>=2). The previous full split case is l=q. When q divides n-1 the displayed bonus vanishes; no strict improvement is claimed.

For (k,n)=(6,6), q=3,l=2, e(6,4,6)=14, T_3(5)=8, this gives d(6,4)>=611/860. For (k,n)=(7,7), q=4,l=3, e(7,4,7)=34, T_4(6)=13, it gives d(7,4)>=958/1197. The equalities for the base numbers are simply the complete 4-family with one edge deleted. These are examples of improvements at the given base sizes, not claims of best known bounds.

## Evidence and formalization

The independent finite regression at d09792084d5afa054dc1cbd36d329ccee92899bf enumerated 48,852 base subsets across 252 arithmetic tests of the exact single-repeat count; 151 instances had nonzero remainder and at least two minimum types. The explicit rank-four families on 12 and 21 vertices had 419 and 5,238 edges, with exact counts by support. The actual checks excluded every one of their 924 and 116,280 potential k-cliques, respectively. The full executed JavaScript function and outputs are preserved in minimum-type-split-regression.json. This is a regression of the construction, not a kernel or extremal upper-bound proof.

The new Lean candidate FleetHelpers.PhysicalPairCount at 34493e13e727f7757892ed0811f895302a4bfd91 formalizes the two-repeat counting step for any uniquely oriented collection of pairs: the output recovers the support and both full fibres, so the number is the sum of the products of admissible fibre counts. It separates these edges from any existing subfamily with at most one repeated colour and transfers the combined cardinality to the registered extremal number. The next specialization is to instantiate the physical links and count the single-repeat split and type-transversal families. It awaits official compiler replay. Neither this module nor the construction solves the rank-three tetrahedron or all-uniformity root.
