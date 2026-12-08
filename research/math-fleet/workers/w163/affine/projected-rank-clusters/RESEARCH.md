# Adaptive projected rank-cluster repair: decoupling spectrum size and rank defect

Generation 19 continuation of sparse-rank-spectrum/RESEARCH.md (4697e49b158c659a53cdd91540557ac75a28dacb), scalar-rank-quotient, and scalar-rank-selection. Analytic research, not a solution of the exact Erdős 161(i) statement. Guarded registry acquisition: 056774ed2a6a30f68c5fd77bac8008251a6f3d6a. The previous sparse-spectrum commit is a fast-forward descendant of the previous worker checkpoint 8bad5b421d4bda448bc2b6a6c281f9f5a2ee8052.

## 1. The new criterion

Keep V=F2^m, E=F2^h symplectic, F: exterior^2 V -> E and M_lambda(x,y)=<F(x wedge y),lambda>. A quadratic Q with polar form induced by F and an arbitrary symmetric binary pair switch g define C(a,x,y) as in scalar-rank-selection. Fix an integer R tending to infinity and a scalar subspace K<=E of dimension k, not necessarily symplectic. For each alternating binary bilinear form T on V define

    B = {lambda: rank M_lambda < R},
    B_T = {lambda: 2 rank(M_lambda+T) < R},
    ell = max{dim L: L <= K and L subset B}.
    pi_H(a) = (lambda -> <a,lambda>) in H*, for H<=E.

Suppose

    1000 sqrt(R) <= k <= h <= R/16,   ell <= k/2,

and for every alternating T there is a subspace H_T <= K with dim H_T >= 3k/4 and

    |pi_(H_T)(B_T)| <= 2^b,  0 <= b <= k/1000.

Then for sufficiently large R, for EVERY Q, g, and subset X of V with |X|>=2^(m-R/64), C has an affine-independent monochromatic set of size >=sqrt(R)/20. H_T may depend arbitrarily on T. There is no bound on |B| or on its span. A sufficient fixed-projection variant replaces the condition for every T by |pi_K(B)|<=2^b: translate B_T by any one of its elements and use rank subadditivity. Unlike quotient repair, K need not avoid the span of B; unlike sparse-spectrum repair, even |B|>=2^(h/2) is allowed. The independent parameter ell is the maximum dimension of a *linear subspace contained in* B intersect K, not the dimension of its span or the log of the entire B.

## 2. Cut estimate with a correction-dependent projection

For a nonempty even anchor mask S, its direction s=sum S is nonzero on an affine-independent historical list. The already established quadratic polarization identity gives the link product modulo vertex signs as

    (-1)^[<F(x wedge y),p_s(x)+p_s(y)>+T(x,y)],
    p_s(x)=F(s wedge x),

with T alternating. Partition a reservoir U by the full E-valued profile p_s. For each pair of profile values a,c the bilinear matrix is M_(a+c)+T. Keep the *full* profile partition for the high-rank blocks. Their total normalized cut is bounded by 2^(h-R/4)2^m/|U|, by the preceding bilinear-character operator norm and Cauchy-Schwarz estimate. On |U|>=2^(m-R/32) this is <=2^(-5R/32).

For the exceptional blocks use only q_s=pi_(H_T) p_s. Let D_(s,H_T)(U)=Pr[q_s(x)=q_s(y)] for independent uniform x,y in U. Their combined probability is bounded by Pr[q_s(x)+q_s(y) belongs to pi_(H_T)(B_T)]. For every value v of H_T*, translation permutes the profile distribution nu, and

    Pr[q_s(x)+q_s(y)=v] = sum_z nu(z)nu(z+v) <= sum_z nu(z)^2.

Thus the full relative cut is <=2^b D_(s,H_T)(U)+2^(-5R/32). Set delta=2^(-b-sqrt(R)). A mask whose projected collision is at most delta has cut <=2^(1-sqrt(R)) for large R, uniformly over all pair switches. Empty B_T is harmless and may use H_T=K.

For the sufficient fixed-projection criterion: if lambda0 belongs to B_T, then for any lambda in B_T, rank M_(lambda+lambda0) <= rank(M_lambda+T)+rank(M_lambda0+T) < R, hence B_T+lambda0 subset B. Projection commutes with translation, so |pi_K(B_T)|<=|pi_K(B)|. This also explains why one should investigate rank-metric list sizes at *shifted* centers, rather than the entire low-rank set.

## 3. Good directions with a genuine linear-kernel defect

For D<=V let J_K(D) be span of all M_lambda(s,-) with s in D and lambda in K. Fix d=floor(R/(4k)). A historical direction span A is good if dim J_K(D)>=(k-ell)dim D for every D<=A of dimension at most d. The zero space is good. Suppose A is good and dim A=p. Exclude v in A. For every D0<=A of dimension j-1, 1<=j<=d, u in A, and lambda in K minus B, exclude v when M_lambda(v+u,-) belongs to J_K(D0). Such a preimage has size <=2^(m-R+k(j-1)); counting ordered generators and choices gives total excluded at most

    2^p + d 2^(m-R+(p+k)d).

For every nonexcluded v and D=D0+<v+u> not contained in A, the map K -> V*/J_K(D0), lambda -> M_lambda(v+u,-) modulo J_K(D0), has a *linear* kernel contained in K intersect B. Its dimension is at most ell, even when B itself has huge size and spans K. Rank-nullity therefore yields dim J_K(D)>=dim J_K(D0)+k-ell>=(k-ell)j. This proves the invariant after extension. For affine-independent points use the translated direction span relative to the first point, as in the predecessor.

## 4. Mixed projection rank and irreversible deletion

A new complication is that repairs may use different H_T. If s_1,...,s_j are independent directions of a good A, let

    Phi: K^j -> V*, (lambda_i) -> sum_i M_(lambda_i)(s_i,-).

Its rank equals dim J_K(span(s_i)) >= (k-ell)j. Restrict Phi to the product H_1 x ... x H_j of arbitrarily different repair scalar subspaces of K. Restricting a linear map to a subspace of codimension c loses at most c rank: extend a basis of the subspace to a domain basis; the c extra images add at most c dimensions. Therefore

    rank Phi|_(product H_i) >= sum_i dim H_i - ell*j >= k*j/4.

This is the key mixed-profile lemma. The primal joint map x -> (pi_(H_i) p_(s_i)(x))_i has this same rank by duality. No independence of the H_i themselves and no symplecticity of H_i are assumed.

Run the two-color even-mask focusing from scalar-rank-selection, keeping all historical anchors in the good affine-independent list. Before adding a point, for any even mask whose projected collision exceeds delta, restrict U to its largest q_s fiber (relative size at least the collision) and irreversibly delete an anchor in that mask. The repair costs <= b+sqrt(R) entropy bits. The repair directions are independent: in the even-coordinate vectors on the historical affine-independent list, the earliest deleted anchor has coefficient 1 in its repair and coefficient 0 in all subsequent repairs. Thus a hypothetical d-th repair constrains d independent directions in a good span. By the mixed rank bound, the reservoir then has size <=2^(m-kd/4), or is empty. Since kd>=R/4-k>=3R/16, this contradicts |U|>=2^(m-R/32), because kd/4>=3R/64>R/32.

For completeness, after repairs the all-equal link indicator for t active anchors has mean at least 2^(1-t)-2^(1-sqrt(R))>=2^-t when 1<=t<=Pmax=floor(sqrt(R)/8). (For t=0 all pairs are permitted.) This follows by the exact even-only Fourier expansion; the empty mask contributes 1. For p<=Pmax, the excluded extension count is <=2^(m-R/2) for large R since (p+k)d<=R/4+R/32000. Excluded vertices and diagonal pairs contribute negligibly to that mean on the maintained density. A nonexcluded anchor has degree >=2^(-t-1)|U|, and at least half its eligible neighbors have a common bit b0. Add it to the b0 group, retain these neighbors excluding the anchor, and preserve each group's monochromatic pair-completion invariant. Each addition costs at most t+3 bits. The first point is unrestricted.

There is no circular density assumption: through Pmax additions and the first d hypothetical repairs the initial restriction and all entropy costs are bounded by

    R/64 + Pmax(Pmax-1)/2 + 3 Pmax + d(b+sqrt(R))
      <= R/64 + R/128 + O(sqrt(R)) + R/2000 < R/32.

We used b+sqrt(R)<=k/500. Hence the d-th repair cannot happen. At least (Pmax-d+1)/2>=sqrt(R)/20 points remain in one monochromatic group for large R. This proves the criterion.

## 5. Explicit separation from both previous spectrum criteria

Take k even tending to infinity, r=floor(sqrt(k)), E=L orthogonal direct sum K with dim L=dim K=k (each symplectic), V=W0 direct sum W1 ... Wk with dim Wi=2r for i>=1 and dim W0=k+1. For a scalar basis e_i of K choose M_(e_i) to be a nondegenerate alternating form supported on Wi. For a scalar basis f_i of L choose M_(f_i) to be the elementary star matrix on W0, with only entries (0,i),(i,0) nonzero. Define F uniquely by these scalar forms and the nondegenerate pairing. Scalar ranks are additive between the disjoint coordinate blocks; every nonzero L scalar has rank 2. Thus

    rank M_(lambda+mu) = 2r wt(lambda) + 2*1[mu != 0]
    (lambda in K, mu in L).

Put q=2^-20, R=2r floor(q k), and m=2rk+k+1. Then R/m -> q, h=2k<=R/16 eventually, and k/sqrt(R)->infinity. For every fixed positive linear-in-m rank threshold all the basis scalars eventually have smaller rank, so the low-rank span is the entire E and the quotient-profile hypothesis is impossible. The low-rank set contains L (at the chosen R and any such threshold), so its logarithmic size is at least k=h/2, invalidating sparse-spectrum focusing with b<=h/1000.

But pi_K annihilates L, and is an isomorphism on K. The projected B is contained in the Hamming ball of weight at most qk in K. For 0<q<=1/2 the binomial sum is <=2^(k H2(q)): multiply the summands by q^w(1-q)^(k-w), which is >= q^(qk)(1-q)^((1-q)k) for w<=qk, and use the binomial theorem. Here H2(q)<=q log2(1/q)+2q=22/2^20<1/1000 (use -(1-q)ln(1-q)<=q and 1/ln 2<2). Thus b=ceil(k H2(q))<=k/1000 for large k. Any ell-dimensional subspace of K contains a vector of Hamming weight at least ell, by taking the sum of row-echelon basis vectors so all pivot coordinates are one. Consequently ell<=qk<=k/2. The fixed-projection criterion applies at R~q m, proving a monochromatic set of size Omega(sqrt(m)) against every switch even though the two preceding individual spectrum hypotheses fail at every constant linear threshold. This is a separation of the stated sufficient conditions, not a claim this block model was inaccessible to all previous methods (in particular the direct block structure also offers large isotropic spaces).

## 6. Next mathematical question

The rank-good selection now depends on the dimension of the largest low-rank linear subspace inside K, while entropy loss depends on the best large-dimensional projection of each shifted rank ball. These are genuinely different invariants. Seek a dichotomy for arbitrary scalar codes: either there is a large K with small ell and small adaptive projected list sizes, or a restriction of the vertex space/alternative nonzero-curvature argument yields a monochromatic set. It is not enough to count B or take its span. There is no general dichotomy proved here, and the original prize root remains open. Standard rank-nullity, rank subadditivity, Cauchy-Schwarz and the preceding even-mask proof are used; external novelty is not established. No stock root checker or official submission is justified. Preserve all W99 priority corrections, W72 receipts and W120's independent ownership.
