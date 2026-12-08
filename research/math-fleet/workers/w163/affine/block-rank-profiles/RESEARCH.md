# Block rank profiles: conditional entropy certificates and exact spectrum envelopes

W163 generation 22, guarded claim 386e0b196af9b8c4058ea01ac909432f9e3548fd, base ebf8268803a3ae7b62a74efcd92a1dee8d01b822. This continues conditional-rank-slices and Gibbs truncation. Full Erdős 161(i) remains open. This is analytic research, not a priority claim.

## 1. Common-radical block elimination

Let V and E be binary vector spaces, M:E -> Alt(V) linear, and T any fixed alternating correction. Choose independent scalar subspaces H_1,...,H_j (direct sum L), not necessarily one-dimensional. Set U_0=V and

    U_i = intersection_(b in H_i) rad(M_b restricted to U_(i-1)).

The actual vertex cost c_i=dim U_(i-1)-dim U_i is the rank of the stacked contraction map, NOT a sum of individual ranks. Earlier H's vanish on later U's, so r_i(a)=rank((M_a+T)|U_i) is constant on cosets of H_1+...+H_i. Write D_i(b)=rank(M_b|U_(i-1)) for b in H_i.

For every a,b with b in H_i, the earlier radical rank-pair inequality applies with U_i (a subspace of rad(M_b|U_(i-1))):

    r_(i-1)(a)+r_(i-1)(a+b) >= 2 r_i(a)+D_i(b).     (1)

Indeed first apply that inequality to the FULL radical of M_b on U_(i-1); restriction to the smaller common radical cannot increase rank. This distinction is essential: merely assuming M_b vanishes on U_i x U_i is insufficient. Also each individual drop delta(a)=r_(i-1)(a)-r_i(a) is nonnegative.

## 2. Exact spectrum-envelope Laplace bound

Fix beta>0. For each block define n_i=|H_i|, a_b=2^(-beta D_i(b)), and

    F_i(beta) = max_{0<t<=1} (1/n_i) sum_{b in H_i} min(t,a_b/t).    (2)

This is a finite explicit certificate: the maximum is attained among t=1 and t=sqrt(a_b). Between consecutive breakpoints the expression is (A t + B/t)/n_i with A,B>=0, hence convex, so a maximum on each closed interval is at an endpoint. Below the smallest breakpoint it equals t. The b=0 term has a_0=1. No approximation or choice of T enters the factor.

On any fixed coset of H_i (or in the quotient by earlier blocks), let u_b=2^(-beta delta(a+b)). Choose b_0 maximizing u_b, say t=u_(b_0). By (1), u_(b_0)u_(b_0+b)<=a_b. Thus u_(b_0+b)<=min(t,a_b/t). Averaging proves E_b u_b<=F_i. Iterating from i=1 to j, using r_i constant on earlier block cosets, gives for EVERY affine coset a+L:

    E_{l in L} 2^(-beta rank(M_(a+l)+T))
      <= 2^(-beta r_j(a)) product_i F_i(beta).        (3)

Consequently for any rank radius r the fraction of this affine coset lying in the rank ball is at most

    min(1, 2^(beta(r-r_j(a))) product_i F_i(beta)).   (4)

The same product without the terminal factor bounds the density in any larger scalar affine coset whose direction space contains L, by averaging over L-cosets. In particular all shifted rank balls are controlled simultaneously.

The one-direction case recovers the EXACT Gibbs improvement: for |H_i|=2 and pivot rank q, F_i=(1+2^(-beta q))/2, since the only other endpoint is 2^(-beta q/2) and AM-GM bounds it. The uniform full-space partition function therefore gains at least g(beta q)=1-log2(1+2^(-beta q)) bits at each radical step, rather than the earlier Jensen lower bound beta*q*2^(-beta*s-1). Since g is concave with g(0)=0, eliminating all nonzero directions of rank <=s now costs at most

    s (d+beta*r) / g(beta*s)                         (5)

when the original rank-r ball has deficiency d. This is valid for arbitrary adaptive choices and newly created low-rank directions. At d=0 take beta->0 to recover 2r; at d growing and s=2r choose beta*s=log2(d+2), giving 2r[d+O(log(d+2))], instead of 4r(1+2d). Formula (3) is stronger than any bound depending solely on max step rank: for a mixed profile the exact separate g terms add.

For arbitrary block, another quick bound is F_i replaced by sqrt(E_b 2^(-beta D_i(b))): average the product inequalities over all ordered pairs to get (E u)^2<=E a_b. The minimum of this and (2) is valid (in fact (2) already controls the average; the pairwise constraints can improve the envelope).

If every nonzero b in H_i has D_i(b)>=q_i, replace all its a_b by a=2^(-beta q_i) in (2). The exact uniform-distance factor becomes

    F_i <= max(2^(-beta q_i/2), (1+(n_i-1)2^(-beta q_i))/n_i).    (6)

This is sharp as a bound based just on the pair-product constraints: all u=sqrt(a), or one u=1 and the others a, achieve the two endpoints. It can capture nearly dim(H_i) bits of entropy loss in ONE radical step, where a one-direction profile captures at most one bit. No assumption of disjoint vertex supports is needed.

## 3. Independent exact weighted count certificate

For each block let q_i=min_{0!=b in H_i} D_i(b). In each H_i-fiber at most one child has 2 delta<q_i: two such children would contradict (1) applied to their difference. Label one designated child 0 (the cheap child if present), and label the remaining n_i-1 children by distinct nonzero symbols. This labeling can depend arbitrarily on the parent coset, so it defines a bijection of the leaves of the coset tree with the Cartesian product of the label sets. Every nonzero label contributes at least q_i/2 to rank along the corresponding path. Telescoping the actual drops gives

    |{l in L: rank(M_(a+l)+T)<=r}|
      <= sum_{I subset [j], sum_{i in I} q_i <= 2(r-r_j(a))}
                   product_{i in I}(n_i-1).           (7)

The empty sum convention yields zero when r<r_j(a). This is a weighted Hamming-ball count with a varying alphabet; it does not require independence of the actual drops. It is distinct from the Laplace bound and may be stronger at small radii. In particular for a single block of minimum rank q>2r, the rank-r ball meets every coset at most once (the familiar rank-distance packing bound).

## 4. Application to the conditional repair theorem

Use the notation of conditional-rank-slices: E symplectic of dimension h, K<=E of dimension k, B={a:rank M_a<R}, B_T={a:2 rank(M_a+T)<R}, and pi_K the symplectic restriction to K. Fix any S<=K contained in B. The preimage under pi_K of an affine Ann_K(S) coset is an affine S^perp coset, with each projected point having exactly 2^(h-k) preimages. Thus the density of pi_K(B_T) in that conditional coset is at most 2^(h-k) times the density of B_T in the preimage coset. Choose arbitrary independent blocks H_i<=S^perp and compute their restricted spectra (independent of T). Let r be the largest integer strictly less than R/2. From (4),

    -log2 rho_S(pi_K(B_T)) >= sum_i [-log2 F_i(beta)] - beta*r - (h-k).   (8)

Here a negative lower bound is harmless. If (8) is >= gamma*k for every such S, with the parameters in the conditional theorem, it certifies Omega(sqrt(gamma R)) monochromatic cliques for every adaptive switch. Alternatively insert (7) divided by product n_i, dropping the nonnegative terminal rank for a uniform bound. These are deterministic certificates using block radical profiles rather than enumeration of all shifted lists or affine translates.

For a concrete large-block regime take p=128, b even tending to infinity, h=p*b, and E an orthogonal sum of p symplectic b-spaces. On p vertex blocks of dimension q=2b*L0, for fixed integer L0>=320, take field-trace symplectic forms M_lambda with lambda in F_(2^b), repeated L0 times on the vertex block. Nonzero scalars on that block have rank q (nondegenerate trace functional); m=p*q. Choose R=q*p/20, or round down. A scalar with rank<R has at most t=floor((R-1)/q)<=6 active blocks. For any S<=B, the number of blocks on which S has nonzero projection is at most 2t: a uniform element of S is nonzero on each such block with probability >=1/2. All other blocks lie entirely in S^perp. Choose those ell>=p-2t blocks in (7), each with n=2^b and q_i=q. Then every conditional list has density at most

    sum_{j<=floor(2r/q)} binom(ell,j)(2^b-1)^j / 2^(b ell)
       <= 2^ell 2^(-b(ell-t)).

The resulting deficit is >= b(p-3t)-p, linear in h, so the earlier conditional focusing criterion holds, e.g. gamma=1/2 for all sufficiently large b (h<=R/16 and h>>sqrt(R)). Yet the unshifted low-rank spectrum contains whole exponentially large scalar blocks. A one-direction radical profile on this example has at most p nonzero steps (any nonzero direction kills all scalar blocks in its support on restriction to its radical), and therefore its exact g certificate cannot give a linear-in-h deficit. The multi-block factor really distinguishes the scalar entropy lost from the number of vertex restrictions. The example is also approachable by direct block structure; no claim that it defeats every earlier criterion. The general certificate permits overlapping vertex support and arbitrary corrections T.

## 5. Remaining dichotomy

This identifies a more precise exceptional regime: no usable conditional block profile with large total spectral gain, and no inexpensive common-radical compression. In particular a large radical step with many scalar dimensions killed cannot be assumed to give only one bit of deficit: when the killed directions have a common radical containing the new vertex subspace, their full rank spectrum must be used. Directions that only vanish as restrictions but have nonzero cross terms are NOT covered by the stronger block inequality; controlling their cross-term entropy is the next real obstacle. The conditional theorem still needs a general dichotomy (or an independent Ramsey argument). No full root proof, no stock root checker or READY_FOR_PUBLISH. External originality unconfirmed; standard rank-distance packing and the previous worker's rank-pair inequality are not new claims. Preserve W99 solved-elsewhere exclusions and W72/W120 independent publication records.
