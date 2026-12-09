# Cofinal absolute stability for the fixed vacancy price, including conditional block repairs

Written mathematical proof and exact finite replay, not a Lean certificate or a proof of CofinalSparseWitnesses.

The unpriced absolute facet result in cofinal_facet_stability.md controls extremizers of edge count, whereas the single-price criterion in signed_row_contraction.md concerns extremizers of p-lambda*v for any fixed lambda>0. The normalization of the vacancy term changes when axes are frozen. The following exact centered correction accounts for that change and gives a uniform absolute stability statement even for priced block changes that remove vacancies at the cost of a few edges.

## Exact centered facet identity

Let H be square-free on Q_n, n>=3, K=2^(n-1), p its edge density and v its geometric empty-square fraction. Put L_n=lambda-priced maximum of p-lambda*v on Q_n, for fixed lambda>=0; denote a particular graph's score P=p-lambda*v. Each directional density p_i is its row edge count divided by K. Each pair density b_ij=b_ji is the empty-square count in that axis pair divided by K/2. Thus mean_i p_i=p and mean_{i<j} b_ij=v. Set b_i=mean_{j!=i} b_ij, C_ij=b_ij-v (i!=j), and

    g_i=p_i-p-2 lambda (n-1)/(n-2) (b_i-v).
    sum_i g_i=0.

For S of size s with m=n-s>=2, let H_y be the 2^s coordinate facets with S frozen. Define the normalized absolute priced deficit of each as

    d_y=m(L_m-P(H_y)).
    D_S=2^(-s) sum_y d_y.

Here the score for H_y uses the vacancy normalization in dimension m, not n. If E_S=sum_{i in S}sum_{j!=i} C_ij and J_S=sum_{i<j in S} C_ij, then

    D_S = m(L_m-P) + sum_{i in S}(p_i-p)
                    - 2 lambda/(m-1) (E_S-J_S).                  (1)
    D_S = m(L_m-P) + sum_{i in S} g_i + R_S,
    R_S = -2 lambda/(m-1) [ (s-1)/(n-2) E_S - J_S ].             (2)
    |R_S| <= 5 lambda s(s-1)/(m-1).                            (3)

Proof. The average restricted score multiplied by m is sum_{i outside S} p_i - (2 lambda/(m-1)) sum_{i<j outside S} b_ij. This is an exact edge and geometric-square count: every outside row and pair is partitioned among the facets, while pairs meeting S disappear. Centering at p,v, the outside sum of C_ij is minus the sum over incident pairs, i.e. -(E_S-J_S). Substitution proves (1). Subtract the sum of g_i and use n-2-(m-1)=s-1 to obtain (2). Since |C_ij|<=1, |E_S|<=s(n-1) and |J_S|<=s(s-1)/2. Also (n-1)/(n-2)<=2. The triangle inequality gives (3). In particular for s=1 the error vanishes exactly.

## Good coordinates at priced maxima

Restriction to a uniformly random coordinate facet preserves the expected normalized p and v. Thus L_n is nonincreasing for n>=2 and bounded, with limit L(lambda). Fix integer k>=1. The telescoping argument in cofinal_facet_stability.md applies without change: there are arbitrarily large n for which a=n(L_(n-k)-L_n) is arbitrarily small. In fact on N<=n<=2N the sum of the k-step gaps is at most k(L_(N-k)-L_(2N)), so some n has a at most twice this expression.

Take any exact priced optimizer H at such n, so P=L_n. For S={i}, nonnegativity of D_S implies g_i>=-(n-1)(L_(n-1)-L_n)>=-a. Since sum g_i=0, at most n*a/(tau+a) coordinates have g_i>tau. Call the others good. For S consisting of s<=k good directions, (2)-(3) yield

    0<=D_S<=a+s*tau+5 lambda s(s-1)/(n-s-1),
    0<=d_y<=2^s [a+s*tau+5 lambda s(s-1)/(n-s-1)].             (4)

This holds for every assignment y and every exact optimizer, with its own good set. For s=0 the exact original deficit is zero.

Choose tau=2^(-4k)/(k+1), then arbitrarily large n with a<=tau^2 and 5 lambda k(k-1)/(n-k-1)<=tau. Choose increasing n as k grows. The exceptional coordinate fraction is <=tau. Every facet obtained by freezing up to k good axes has normalized absolute priced deficit at most 2^k(tau^2+(k+1)tau)=O(2^(-3k)). This is not just a relative density statement.

For a parent conditioned facet F of dimension m>=3, write d=m(L_m-P(F)); for a candidate further axis i let d_0,d_1 be the two child deficits. The singleton version of (1), with statistics computed in F, gives

    g_(i|F)=(d_0+d_1)/2 - (m-1)(L_(m-1)-L_m) - (m-1)d/m.      (5)

Consequently g_(i|F) tends to zero uniformly for every i with S+i good, |S+i|<=k. For arbitrary i not frozen, (5) gives the lower bound -a-d. All of these claims use only a fixed nonnegative price.

The parity replacement of row i is square-free, retains K/2 edges in that row, and removes every vacancy involving i. Its raw score gain, measured in edge units, is K(1/2-p_i+2 lambda b_i). Therefore in any dimension m>=2, for a graph of normalized absolute priced deficit d, its row slack

    r_i=p_i-1/2-2 lambda b_i >= -d.                            (6)

For an optimizer d=0; even after conditioning as above the lower bound tends to zero. Moreover for m>=3, r_i-mean r = g_i+2 lambda (b_i-v)/(m-2). Equations (4)-(5) imply uniform conditional equalization of this nonnegative row replacement slack on all good directions. This extends absolute directional stability from ordinary density to the fixed vacancy-price objective; no symmetry of the graph is assumed.

At any differentiability point lambda>0 of the convex limiting maximum L(lambda), all these conditioned facets have the *same* limiting p and v, uniformly in S,y. Indeed for 0<h<lambda, P(F)-h*v(F)<=L_m(lambda+h) and P(F)+h*v(F)<=L_m(lambda-h). Here P(F) tends uniformly to L(lambda) by (4), and m>=n-k tends to infinity. First take the cofinal limit for fixed h, then h down to zero. This squeezes v(F) to -L'(lambda) and p(F) to L(lambda)-lambda L'(lambda). In particular the common good-row slack in (6) tends to L(lambda)-1/2+lambda L'(lambda). It is nonnegative. The argument does not assert differentiability at all prices.

## Absolute budget for all conditional block repairs

For a graph F in Q_m use the raw score Phi(F)=e(F)-4 lambda Z(F)/(m-1), where Z counts geometric empty squares. Its unrestricted raw maximum minus Phi is 2^(m-1)d. Fix any nonempty set I of r<=m internal directions (not necessarily good). For each I-fiber B obtained by freezing all other bits, let Delta_B be the maximum raw score improvement from modifying arbitrary edges internal to B while leaving every other edge of F fixed, subject to square-freeness of the whole F. The improvement includes changes in every affected square, including mixed squares. The old filling is an option, so Delta_B>=0. Then

    sum_B Delta_B <= 2 * 2^(m-1) d,
    mean_B Delta_B <= 2^r d.                                  (7)

Proof: partition the I-fibers by the parity of the frozen outside bits. A square wholly in I touches one fiber. A square wholly outside I has no modified edges. A mixed square with one axis in I has its two I-edges in adjacent fibers, opposite outside parity. Therefore simultaneously carrying out independently optimizing modifications in all fibers of one parity is feasible and its raw score gain is exactly the sum of their individual gains, because no affected square has modified edges in two chosen fibers. The better parity has at least half the summed gain. It cannot exceed the global deficit. This proves (7), also when all axes are internal and one parity is empty. The factor two is sharp for every lambda>=0: the two-opposite-edge graph in Q2 has two individually addable opposite missing edges, one in each fiber of their direction; adding both is forbidden, each individual gain is one, and the unrestricted raw deficit is one.

Apply (7) to every conditioned facet in (4) and every internal block with r<=k. The mean optimal raw improvement is uniformly O(2^(-2k)). Hence for every epsilon>0 the proportion of fibers supporting a repair with gain at least epsilon tends uniformly to zero (Markov). This includes repairs that add edges, edge-neutral vacancy improvements, and repairs removing finitely many edges in exchange for sufficiently many vacancies. In particular if lambda>0, an edge-neutral repair removing at least epsilon*(m-1) geometric vacancies gains at least 4 lambda epsilon; a repair losing ell edges and removing at least (ell/(4 lambda)+epsilon)*(m-1) vacancies gains at least 4 lambda epsilon. The same negligible-fraction conclusion holds for these events, even when the local boundary edges have many detours. The uniform bound concerns each fixed choice of S,y,I, not a simultaneous claim over adaptively chosen axes depending on the fiber.

Thus any hypothetical positive limiting maximum at a fixed price admits extremely robust conditional local optimality along a cofinal sequence. To use this toward the root one would still need to exhibit a positive average priced gain from a bounded or slowly growing block in some conditioned facet, or derive a direct contradiction from the resulting robust stationary laws. Equation (7) provides a quantitative test for such a construction. It does not by itself find a block repair or bound the cumulative coordinate-sweep penalty.

## Exact finite replay

The independent integer-scaled replay reconstructs each conditioned facet in canonical edge order and tests the centered and literal deficit identities at five rational prices (including zero), enumerates all admissible replacements of each 1- or 2-axis block, recombines the optimizing fillings by both parities, and checks literal square-freeness and score additivity. It exhausts all 15 Q2 and 2,902 Q3 square-free graphs; larger deterministic greedy samples and named witnesses in Q4/Q5 are not exhaustive. Global priced deficits are computed by exhaustive maxima only in Q2/Q3; larger samples check recombination directly without assuming maxima. The scaled scalar arithmetic is exact integer arithmetic on these dimensions. No inference to the asymptotic limit uses a finite extrapolation. Results: {"schema":1,"graphs":{"2":15,"3":2902,"4":49,"5":50},"prices":[[0,1],[1,4],[1,1],[3,1],[7,3]],"facet_identity_checks":52230,"centered_error_checks":52230,"literal_facet_checks":25480,"singleton_optimality_checks":120,"conditional_identity_checks":43530,"block_candidates":442312,"block_feasible":349453,"parity_recombinations":186820,"global_deficit_checks":87210,"sharp_factor_checks":10,"price_row_checks":45910}.

Run node priced_cofinal_blocks_replay.js and compare stdout with priced_cofinal_blocks_replay.json. No new kernel certification or exact root proof is claimed.
