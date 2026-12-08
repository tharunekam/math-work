# Local cut pseudorandomness in the intermediate symplectic feature window

Research handoff only, extending 609d8a6038d7286a242d763b1a956381d9381013. The live worker checkpoint is c0c3958b76c5321ef910e8f6415a07044b814351. CONTROL revision 5086 still records generation 17 (expiry 2026-12-08T14:34:55.644Z); legacy eligibility and the fleet guide were not independently resolved. No modification of the live worker, registry or root claim. The distinct proposed scope is relative cuts on adaptively chosen dense reservoirs, not the prior zero-curvature inverse theorem or its global analytic-rank bound.

## Theorem

Let V=F2^m, N=2^m, W=exterior^2 V, and E=F2^h with h even and nondegenerate alternating symplectic pairing. Let F:W->E be uniform linear, B(z,z')=<F(z),F(z')>. Suppose sqrt(m)=o(h), h=o(m). Write K_a(x,y)=(-1)^Q((a+x) wedge (a+y)) for any quadratic Q with polar B. For a nonempty reservoir U subset V define cut_U as in adaptive-quadratic-cut/RESEARCH.md but with both averages over U. Fix constants 0<beta<=1/32 and A>0, put delta=2^(-A sqrt(m)), and d=floor(m/(4h)). With probability 1-o(1) over F, simultaneously for every U of size >=2^((1-beta)m), every quadratic Q with this polar form, and every quadratic H:V->F2, all except at most 2^(d+1)delta^(-d) nonzero directions s have

    cut_U((-1)^[B(x wedge y,s wedge (x+y))+H(x+y)]) <= 2 delta.

In particular the exceptional set has cardinality 2^o(m), even if U is chosen after F or an arbitrary adaptive pair switch. For every such U, every sign matrix G, every fixed product K_T and epsilon=2^(-A sqrt(m)/3), at most

    (1+2^(d+1)delta^(-d))/(epsilon^2-2 delta)

anchors a can have cut_U(G K_T K_a)>epsilon. This is also 2^o(m). The bound on the first display is uniform over H, including bilinear corrections and vertex signs. It is a relative discrepancy statement on a reservoir, not a global cut bound with an exponential-in-m error. It escapes the old global analytic-rank limitation by separating feature profiles.

## 1. Two uniform random linear algebra properties

For lambda in E define M_lambda(x,y)=<F(x wedge y),lambda>. For lambda!=0, this is a uniform alternating matrix on V, since F's exterior basis labels are independent uniform vectors. With probability 1-o(1), simultaneously all lambda!=0 have rank >=3m/4. Indeed if the radical contains a q-dimensional subspace, the vanishing of matrix entries on its q basis vectors against all V imposes q(m-q)+binom(q,2) independent constraints after basis change. The number of q-subspaces is <=2^(q(m-q+1)): count ordered independent q-tuples (<=2^(mq)) and divide by the number of ordered bases of a q-space (>=2^(q(q-1))). Thus for q=ceil(m/4) the probability is <=2^(q-binom(q,2)). Union over <2^h lambda still tends to zero, since h=o(m). In particular ranks of M_lambda-M_mu for lambda!=mu are >=3m/4.

Also, for EVERY independent tuple s_1,...,s_d in V, the map

    L_s: z -> (F(s_1 wedge z),...,F(s_d wedge z))

has rank >=hd-3d. To see this, extend the tuple to a basis of V. Restrict z to the span of its last m-d basis vectors. The hd by (m-d) matrix consists of independent fair bits (distinct basis exterior edges). Rank deficit at least q=3d implies a q-dimensional left kernel. At most 2^(hd q) candidate ordered generating tuples for such a kernel; any independent tuple imposes q(m-d) independent conditions on the matrix columns. Hence the failure probability is bounded by 2^(-q(m-d-hd)). Union over at most 2^(md) tuples costs at most 2^(md-3d(m-d-hd)), which tends to zero because hd<=m/4 and d=o(m). If hd<3d the lower rank claim is vacuous; asymptotically h>=4. Both good events depend only on F.

## 2. A relative cut bound in terms of exact profile collision

Let p_s(x)=F(s wedge x). Let mu_s(a)=Pr_{x in U}[p_s(x)=a], and C_s(U)=sum_a mu_s(a)^2 = Pr_{x,y in U}[p_s(x+y)=0]. In the even mask expansion from adaptive-quadratic-cut/RESEARCH.md the first term becomes

    B(x wedge y,s wedge (x+y)) = <F(x wedge y),p_s(x)+p_s(y)>.

Every H(x+y) with degree <=2 equals H(x)+H(y)+H(0)+L(x,y), where L is its polar bilinear form. Remove vertex signs and constant. On the profile block p_s(x)=a,p_s(y)=b the kernel is the character of bilinear form M_(a+b)+L. By the rank-distance property above, at most one lambda in E has rank(M_lambda+L)<m/3: two such forms would have difference of rank <2m/3, contrary to >=3m/4. This is essential: the exceptional profile difference need NOT be zero; L can exactly cancel one of the forms.

For any lambda, Pr[p_s(x)+p_s(y)=lambda]=sum_a mu_s(a)mu_s(a+lambda)<=C_s(U) by Cauchy-Schwarz. Hence the total contribution of the exceptional blocks to any cut test is bounded by C_s(U).

For every other block the normalized bilinear character matrix on V has L2 operator norm 2^(-rank/2). Indeed the Gram kernel after averaging over y is 1[(M^T)(x+x')=0], and each coset has relative size 2^(-rank); Cauchy-Schwarz on cosets gives the operator bound (and a constant-on-cosets vector gives equality). Write f_a(x)=1[ x in U, p_s(x)=a] f(x) for a test |f|<=1 on U, and similarly g_b. Under ambient normalization sum_a ||f_a||_2^2<=|U|/N; Cauchy-Schwarz then gives sum_a||f_a||_2<=2^(h/2)(|U|/N)^(1/2), and the same for g. Summing the high-rank blocks and converting the normalization from V to U yields

    cut_U <= C_s(U) + 2^(h-m/6) N/|U|
           <= C_s(U) + 2^(h+(beta-1/6)m).

The error is exponentially small in m, even though the global cut error cannot in general beat the much larger feature collision floor 2^-h. This argument applies to all U and H simultaneously, without taking a union bound over either.

## 3. Subexponential number of high-collision directions on any dense reservoir

Set S={s!=0 : C_s(U)>delta}. If S empty there is nothing to prove. Draw z=x+y for independent uniform x,y in U, and sample d independent uniform elements s_i of S with replacement (here independent means independent draws, not linear independence). The probability over z that F(s wedge z)=0 is C_s(U). By Jensen applied to the nonnegative conditional fraction of S annihilating z,

    Pr[F(s_i wedge z)=0 for all i] > delta^d.

The probability the sampled tuple is linearly dependent is at most sum_(i=0)^(d-1) 2^i/|S| < 2^d/|S|, since the span of previous draws has at most 2^i elements. Conditional on any independent tuple, z lies in the kernel of L_s of size <=2^(m-hd+3d). The distribution of x+y has point masses <=1/|U| (each x determines at most one y), so the probability of this event is at most 2^(beta m-hd+3d). Combining,

    delta^d < 2^d/|S| + 2^(beta m-hd+3d).

Now hd=m/4-O(h), d=o(m), beta<=1/32, and -log2(delta^d)=A d sqrt(m)=o(m). Thus the second term is at most delta^d/2 for all large m. Rearrangement yields |S|<2^(d+1)delta^(-d). Since d=O(m/h), the log of the bound is O(m^(3/2)/h)=o(m). For s outside S, Section 2 gives cut_U<=delta+2^(h+(beta-1/6)m)<=2 delta. No entropy assumption on U beyond its cardinality was used.

## 4. Odd masks and dense-reservoir reset

Apply the existing Gram-packing argument with normalized inner product on U x U. For two distinct anchors a,b, the pair K_a K_b is an even mask with s=a+b, so its relative cut is <=eta=2 delta unless a+b in S. The graph of exceptions on any set of anchors has degree <=|S|. A greedy independent subset has at least a 1/(1+|S|) fraction of the anchors. On that subset the normalized Gram correlations of K_T K_a times arbitrary product test functions are <=eta. If each correlates with G by >epsilon, Cauchy-Schwarz gives count <=1/(epsilon^2-eta). Multiplying by (1+|S|) proves the asserted bound. This is uniform over all G including adaptive switches, and all fixed T (which may depend on U and F).

For any fixed U, and any old anchor list of t=O(sqrt(m)) elements, at most 2^o(m) new anchors a create ANY bad new mask (even or odd) on U: for each even T of old anchors use the preceding odd-mask bound, and for each odd T exclude a+sum(T) in S or equal to zero. The union has at most 2^t terms; additionally excluding the affine span costs <=2^t. Existing bad masks on U are not cured. Thus in a fixed large reservoir one may select a whole affine-independent list of t anchors, even from prescribed dense subreservoirs, whose link-intersection graph has relative cut discrepancy <=epsilon from density 2^-t under arbitrary G. In particular almost all ordered t-tuples from any fixed such U have all masks good on U (union bound over the first failure, each step having 2^o(m) bad choices). This conclusion is not conditioned on the tuple being monochromatic.

## 5. Remaining gap and precise next step

The global cut method from the earlier handoff only reached O(sqrt(h)) for this model. The new theorem proves that intermediate-rank features have overwhelmingly many good anchor directions relative to every large reservoir, and that arbitrary G cannot destroy that local abundance. The obstruction to a full square-root monochromatic construction is now the persistence of previously selected odd masks when the common-neighborhood reservoir shrinks: a mask good on U can become bad on a dense subset of U, and Section 4 bounds bad NEW anchors, not the old ones. In particular one must not iterate the fixed-U reset as if the reservoir stayed fixed. Investigate a repair/reselection scheme that preserves enough already-monochromatic anchors, or a stronger multireservoir packing bound controlling odd-mask persistence. Even-mask failure can be tracked directly by the exact collision statistic in Section 2. A heavy profile fiber can be retained at a cost of at most -log2(delta) bits when C_s>delta, while fixing an independent direction costs h-O(1) dimensions in the random joint-map model; this suggests an entropy-accounting repair, but is not yet a proof for odd masks.

This is an analytic research theorem, not the root, not an official checker receipt, and not a claim of external priority. Standard ingredients (finite-field bilinear character orthogonality, rank-metric distance, Jensen's inequality and Gram packing) are acknowledged; the novel proposed application is the relative-reservoir bound in this feature ensemble. Prior W99 exclusions and W72 receipt reconciliation remain unchanged.
