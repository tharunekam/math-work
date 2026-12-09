# Arbitrary vacancy quadratic-scale defect matching

2026-12-09 UTC, w57 generation 3, run w57-erdos99-20261205. Written mathematics, not independently reviewed or Lean-verified. Follow-up to QUADRATIC-STRESS-DEFECT-MATCHING.md, eliminating its vacancy independence assumption. Uses the same original finite missing-component exchange, injective rounding and face matching argument.

## Stronger statement

Keep all the hypotheses and definitions of that note, except that the unassigned vacancy set F may be arbitrary. Let b be the number of vacancies with at least one vacant unit neighbor. Set

    G = min(12 m epsilon^2 + 12 f epsilon,
            18 m epsilon^2 + 10 b epsilon).

Then every original triangle-free global optimizer with the stated finite-component alignment has an original matching of t nonunit edges with squared gaps strictly less than delta, for every delta>0, satisfying

    10 t >= 2m - 6f - 2G/delta.                          (1)

In particular the choice delta=4G/m (m>0, epsilon>0) gives 20t>=3m-12f. As before f<=tau-1, where tau is the original diameter-graph minimum vertex-cover number.

This generalizes the independent-vacancy result (b=0). The first alternative in G is useful when there are many nonisolated vacancies.

## Proof of the first energy budget

Use the finite-support displacement of rounded labels S, as in the preceding note, and extend by zero on all vacancies. Each occupied unit lattice edge has nonnegative squared gap g_e=2t_e+q_e, where t_e=(y-x) dot (u_y-u_x) and q_e=|u_y-u_x|^2. The complete triangular lattice has unweighted equilibrium. Summing t_e over all full-lattice edges gives zero by finite support. The edges with both endpoints vacant have t_e=0. Each edge crossing from vacant to occupied has |t_e|<=epsilon, and there are at most 6f such edges. Hence the sum of the linear terms 2t_e on the occupied edges is at most 12 f epsilon. Also

    sum_{occupied edges} q_e <= 2 sum_{occupied x} deg(x) |u_x|^2
                              <=12 m epsilon^2.

This proves sum g_e<=12 m epsilon^2+12 f epsilon. No stress condition at an adjacent vacancy is required.

## Proof of the second energy budget

Let I be the set of isolated vacancies, so |F minus I|=b. Every six-neighbor ring about a member of I is fully occupied. Give occupied unit edges weight one plus the number of rings about I containing that edge. At an occupied vertex x, k_x is its number of vacant neighbors and i_x the number of isolated vacant neighbors. As in the positive equilibrium construction, each isolated missing direction is exactly replaced by the sum of its two additional ring directions. Thus

    sum_{occupied y neighbor x} w_xy (y-x)
      = -sum_{v in F minus I neighbor x} (v-x).

The weighted degree is 6-k_x+2i_x<=6+i_x<=9: the isolated vacant neighbors form an independent set of the six-cycle. By summation by parts the weighted sum of longitudinal strains equals the negative sum of u_x dotted with the displayed residual forces. Its absolute value is at most epsilon times the number of occupied-to-nonisolated-vacant unit edges. Each of the b nonisolated vacancies has at least one vacant neighbor, so this number is at most 5b. Consequently

    sum g_e <= sum w_e g_e <= 10 b epsilon + 18 m epsilon^2.

Here w_e>=1 and all occupied g_e>=0. The bound on the quadratic term is the same weighted-degree estimate as before. This proves the second alternative in G and completes the energy inequality.

## Matching and denominator scale

As in QUADRATIC-STRESS-DEFECT-MATCHING.md, at least 2m elementary faces touch rounded original sites, at most 6f of these are lost to vacancies, and each remaining face consists of three original sites. Every such face has a positive gap if the original is triangle-free. At most 2G/delta faces can contain an edge of gap >=delta. A maximal fine-edge matching covers the remaining faces with at most ten face stars per matched edge, proving (1).

For m>6f, set delta=2G/m. Then 10t>=m-6f>0. Consequently if every relevant original squared distance is rational of reduced denominator <= m/(2G), the original contains an exact triangle. A positive rational gap would be at least delta, ruling out all fine edges.

More generally, suppose along a sequence of original optimizers D tends to infinity and the coherent finite components have m>=c D^2 rounded original sites and epsilon<=K/D for constants c,K>0. Use the previously derived true-optimality estimate f<=tau-1<=C D for some constant C. Then

    G/m <= 12 (K^2 + CK/c)/D^2.

Thus with delta=48(K^2+CK/c)/D^2, (1) gives 20t>=3m-12f, a positive-density disjoint original nonunit matching whose rational squared-distance denominators exceed D^2/[48(K^2+CK/c)]. With delta=24(K^2+CK/c)/D^2, any uniform upper bound on those denominators at or below its reciprocal forces an original exact triangle for sufficiently large D.

The global optimality input matters: without its f=O(D) bound, adjacent-vacancy linear stress error need not be of quadratic scale on average. The new argument neither requires small vacancy clusters nor rules out nonlinear six-ring motions. It does not establish the hypothesis m>=c D^2 with phase alignment O(1/D) in arbitrary original optimizers, and it does not exclude irrational gaps. No unrestricted root proof or native Lean verification is claimed.
