# Single-angle escape and two-dimensional modular relation-lattice budget (research only)

This extension explicitly removes the opposite angular class from BOTH colors. It is a balanced mask, not one-sided thinning. Retain angle zero, even L variable rows, odd m, all variable and context count pairs of the prescribed parity. Then n0=2^(L-2)(m+1)^2 per color. All selected coherent labels of FIXED-CONTEXT-RANK.md are still attained, and their exact palette m*2^L is o(n0/sqrt(log n0)) when m=L+1. The opposite-angle obstruction is no longer applicable. We analyze a different actual edge set containing every B point.

## Fixed mismatch anchor and weighted actual fiber bound

Choose one variable row i. For every word t of even parity and every (k,l) of odd parity, select the edge from A(t,0,0) to B(t xor 2^i,k,l). There are exactly n0 distinct selected edges, one for each B point. Factor out the common variable rows and tail. Write f_{h,j} for P_h or V_h, F_{h,b}=N(f_{h,b}) f_{h,1-b}, C(k,l) for the raw context product. Let u=t with row i deleted, b=t_i (determined by parity of u), F(u)=product_{h!=i} N(f_{h,u_h}), and Q_{-i}=N(tail) product_{h!=i,j}N(f_{h,j}). The actual squared distances satisfy
    4 D/Q_{-i} = F(u) R_b(k,l),
    R_b(k,l)=N(F_{i,b} C(0,0)+F_{i,1-b} C(k,l)) > 0.
Positivity follows from disjoint colors (or private row i norm). For fixed u, the R values are squared distances from a nonzero pin to a coset of the rank-at-most-4 group of context factors; the uniform finite-rank circle theorem gives at most C(4) choices (k,l) for each value. Injectivity of the context product was proved previously.

For an anchor edge define the actual dirty-row set
    B(u,R)={h!=i : private prime p_{h,1-u_h} divides R}.
If another anchor edge with word v has the same label, equality F(u)R=F(v)R' implies every changed row h lies in B(u,R). Indeed p_{h,v_h} divides F(v), and because the prime is private it does not divide F(u) when u_h!=v_h. There are at most 2^|B(u,R)| possible v, and at most C(4) contexts for each v. Summing reciprocal fiber upper bounds gives the unconditional actual-palette inequality
    K >= (1/C(4)) sum_(anchor edges) 2^(-|B(u,R)|)
      >= n0 / (C(4) * 2^E),
where E is the average dirty-row count over these n0 selected edges. The second inequality is Jensen's inequality (convex x->2^(-x)); equivalently a constant bound on E gives a constant positive fraction of bounded-budget edges. This is not an upper-envelope estimate.

A magnitude-only special case: R<=4 p_i q_i max(p_i,q_i) (65*13)^(2m), by |x+y|^2<=2|x|^2+2|y|^2, since N(C(k,l))<=65^(2m)*13^(2m). If all remaining private primes exceed this bound then E=0 and K>=n0/C(4). Freezing s nonseparated common rows loses a factor at most 2^s and still excludes the target when s=o(log log n0). However the following stronger order-lattice argument does not require private primes bigger than the residual norm.

## Two-dimensional relation lattices

The context ratios in Q(i)^* are
    A = C(1,0)/C(0,0)= (7-4i)/13 = bar(W)/bar(U),
    B = C(0,1)/C(0,0)= (7-4i)/5 = U/W.
Thus C(k,l)=C(0,0) A^k B^l. For a private prime p=p_{h,j}, h!=i, all factors of F_{i,b},F_{i,1-b},C(0,0) are units in BOTH split components. This uses private-prime disjointness and p not 5,13. Write A_s,B_s for the images in F_p^*, s=+,-. Then p divides R iff in at least one split component
    A_s^k B_s^l = -F_{i,b,s}/F_{i,1-b,s}.
For that component define lambda_{p,s} as the minimum sup norm of a nonzero integer pair (a,b) with A_s^a B_s^b=1. The solutions of a fixed target equation, when nonempty, lie in a coset of this relation lattice. Partition [0,m]^2 of integer pairs into intervals of lambda_{p,s} consecutive integer coordinates on each axis. Any cell contains at most one solution: otherwise their difference is a nonzero relation of sup norm <lambda. So the number of solutions in the box is <=ceil((m+1)/lambda)^2. Restricting to odd parity cannot increase this. Since m is odd, odd-parity context pairs have cardinality (m+1)^2/2. The fraction for one component is at most 2(1/(m+1)+1/lambda)^2.

In the full anchor set, each u ranges uniformly over all 2^(L-1) words and each context over the odd-parity pairs. Each choice of the unused private prime at row h occurs for half the u; b can vary with u, but the count bound was uniform in its target. Union bound over two components and average over the two choices:
    E <= sum_{h!=i,j=0,1,s=+,-} (1/(m+1)+1/lambda_{p_{h,j},s})^2
      <= 8(L-1)/(m+1)^2 + 2 sum_{h!=i,j,s} lambda_{p_{h,j},s}^(-2).
This gives a root-scale obstruction even with all variable primes far BELOW the magnitude of R and no opposite angle at all.

The shortest lattice length also has an elementary logarithmic lower bound. A=bar(W)/bar(U), B=U/W are multiplicatively independent in Q(i) by their valuations at the distinct Gaussian prime factors U and bar(U). For any nonzero (a,b), write A^a B^b=X/Y with Gaussian integers X,Y, each a product of |a|+|b| factors from U,W and their conjugates. X!=Y. Each absolute value is <=13^((|a|+|b|)/2). If (a,b) is a relation in one split component then p divides N(X-Y), a positive integer <=4*13^(|a|+|b|). In particular
    lambda_{p,s} >= log(p/4)/(2 log 13).
For example, if the chosen private primes in both slots of row h are >=exp(c h) for a fixed c>0 (discard finitely many small rows), the reciprocal-square sum is bounded uniformly in L, even though m may be much larger than the largest log prime. More generally bounded sum_{h,j} (log(p_{h,j}/4))^(-2) suffices. For m>=c' sqrt(L) the first term is bounded. Then E=O(1) and K>=c'' n0, excluding the required little-o bound. In particular the selected-palettes little-o regime m=L+1 is excluded for this widely separated private-prime construction, even after completely removing the opposite angular class.

Necessary escape for this single-angle family at m>>sqrt(L): the actual expected dirty-row count must grow enough to offset sqrt(log n0), since K>=n0/(C(4)2^E). Thus a hypothetical root sequence needs E - (1/2)log_2(log n0) -> +infinity. The displayed order-lattice upper bound then forces growth of the reciprocal-square relation budget, not merely the existence of a few exceptional residual factors. The result does not exclude arbitrary non-product coordinates, nonuniform incomplete count masks, rapidly growing shared-context rank, or choices with many small modular relations. No claim of a positive root construction.

## Independent review and finite checks
Ordinary proof review checks: residual formula divides by 4 only after common Gaussian factor removed; every B point has a unique anchored A type; rank bound uniform despite pin and scale changing; equal labels can change only rows whose unused private prime divides the actual residual; weighted sum counts each label at most once; b may depend on u but lattice coset occupancy bound is uniform. Both split components are used, not a single necessary residue. Lattice shortest-length lower bound uses a nonzero Gaussian integer, guaranteed by valuation independence, so no invalid norm upper bound on zero. Finite source computes full single-angle palettes, all fixed mismatch anchor palettes, actual residual budgets, and exact shortest relation lengths. Same-worker review, no external reviewer. Elementary Lean candidates remain uncompiled and ESS is not assumed as a custom axiom.
