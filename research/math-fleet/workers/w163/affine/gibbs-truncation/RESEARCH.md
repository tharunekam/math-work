# Dynamic Gibbs rank truncation

Companion to the weighted popular-overlap compression handoff on the same isolated W163 branch. No modification to the active generation-20 owner, no root solution, no external priority assertion.

## 1. Adaptive elimination at a fixed rank threshold

Let M:E -> Alt(V) be linear over F2, dim E=h, and T any fixed alternating form. For a vertex subspace U define

    r_a(U) = rank((M_a+T)|_(U x U)),
    Z_U(beta) = sum_(a in E) 2^(-beta r_a(U)),
    f_U(beta) = h-log2 Z_U(beta).

Here beta>0. The quantity f_U is nonnegative and nonincreasing under restriction of U. For every real s>0 there exists W<=V such that

    for all l in E, rank(M_l|W) is either 0 or >s,
    codim W <= (2^(1+beta*s)/beta) f_V(beta).               (1)

This removes low-rank directions that are CREATED by earlier vertex restrictions, not just directions of low initial rank.

Proof. At current U, if a nonzero form D=M_l|U has rank q<=s, pass to U'=rad D. Let p_U(a)=2^(-beta r_a(U))/Z_U, the Gibbs probability. Rank subadditivity gives |r_(a+l)(U)-r_a(U)|<=q. In particular

    p_U(a+l)>=2^(-beta q) p_U(a),

so its overlap w(l)=sum_a min(p_U(a),p_U(a+l))>=2^(-beta q). In the weighted rank-drop inequality of popular-overlap/RESEARCH.md, use p_U as the weights for this single step. With delta_a=r_a(U)-r_a(U')>=0 we obtain

    E_(p_U) delta_a >= (q/2) w(l) >= q 2^(-beta*s-1).

The weights can safely change between steps because the free energy, not a fixed weighted mean, now serves as the potential. Indeed

    log2 Z_U' - log2 Z_U
      = log2 E_(p_U) 2^(beta delta_a)
      >= beta E_(p_U) delta_a
      >= beta q 2^(-beta*s-1),

by Jensen. Each step costs q dimensions, and strictly decreases dim U, so the process stops at a W satisfying the desired rank gap. Telescope the log increases using Z_W<=2^h. This proves (1). One may pick ANY nonzero low-rank restricted scalar direction at each step; no choice of a special basis or of a stable initial low-rank span is needed.

## 2. Entropy-sensitive rank-ball compression

If A={a:r_a(V)<=r} has density 2^-d, then Z_V>=2^(h-d-beta*r), so (1) gives

    codim W <= 2^(1+beta*s)(r+d/beta).

Taking beta=1/s gives the particularly transparent bound

    codim W <= 4(r+s*d).                                  (2)

This applies even if T is not in the scalar image. If s>=2r, every difference a+b with a,b in A has rank <=2r initially and hence on W. The terminal rank gap forces all of them to vanish on W. Their linear span L=span(A+A) is therefore annihilated in its entirety, and dim L>=log2|A|=h-d since a fixed translate of A is contained in L. This is an elementary dimension-versus-cost tradeoff for an arbitrary low-rank ball, with no affine-flat, overlap, sumset or doubling hypothesis:

    s=2r (r>0): codim W<=4r(1+2d),    codim L<=d.

For r=0 the differences already vanish on all of V. Unlike the preceding use of the external 8A theorem, this annihilates the ENTIRE difference span of A rather than merely a large subspace in a bounded sumset. Its cost can grow linearly with deficiency d; it is useful for a sublinear rank threshold r such that r(d+1) is a small fraction of m. For r proportional to m and d growing, this does not give a useful vertex bound.

## 3. Symplectic quotient and stronger terminal invariant

In the quadratic feature model take E symplectic. At the terminal vertex space W put K=ker(l -> M_l|W). Then F(exterior^2 W) lies in K^perp, with symplectic quotient E'=K^perp/(K intersect K^perp). Every nonzero scalar of E' has rank >s on W: choose its representative in K^perp outside K, and use the rank gap of (1). This is valid even when restrictions create many new low-rank forms. The earlier static pruning theorem had to subtract 2 codim W from a rank gap known only BEFORE restriction.

In particular if A is as in Section 2, s>=2r and r+s*d<= (1-epsilon)m/4, then W has dimension >=epsilon*m, K contains L and dim E'<=codim L<=d. If d=O(sqrt(m)), elementary common-isotropic extension and graph Ramsey yield Omega(sqrt(m)) monochromatic vertices under any switch. If L is coisotropic (in particular if A affinely spans E), the quotient is zero and the conclusion is Omega(m). The same graph-scale conclusion needs no bound on d beyond the vertex-cost budget in this coisotropic case.

For any s, if the terminal quotient dimension h' is in the intermediate window of the earlier minimum-scalar-rank focusing theorem (100 sqrt(R')<=h'<=R'/16 with R' the actual minimum scalar rank there), it can be applied directly using the NEW minimum rank on W, without a separate loss estimate. If h'=O(sqrt(m)) the elementary argument already applies. Thus the new primitive supports a future multithreshold strategy. It does not guarantee that the quotient lies in either favorable window at a linear-in-m threshold.

## 4. Verification and scope

The free-energy argument uses only rank subadditivity, the previous elementary radical rank-pair inequality, weighted overlap, and Jensen. The companion executable audit uses exact dyadic integer weights at beta=1 on small examples, verifies the overlap and drop inequalities at every adaptive step, checks the Gibbs log potential numerically as a diagnostic, and verifies the terminal rank gap and the annihilation of the entire original low-rank difference span. The asymptotic proof is analytic. The four Lean candidates in the popular-overlap directory formalize the weighted arithmetic, not this full finite-dimensional theorem or Jensen. External originality unconfirmed. No official checker, root proof or submission.

Next: use the rank partition function (rather than absolute list cardinality) as a multiscale control parameter. The remaining obstacle is a general dichotomy providing enough entropy budget to prune new low-rank directions at a linear threshold or enough projected entropy deficit to focus directly. The original prize endpoint remains open.
