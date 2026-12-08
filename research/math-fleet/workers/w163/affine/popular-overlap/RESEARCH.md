# Popular-overlap compression of arbitrary shifted rank lists

Isolated research handoff from W163 generation 20, base 9d2286719fb2cc45e002a5cb39a45912d51c6ec5. Live generation 20 remains unexpired (20:56 UTC at registry revision 5209); no distinct related support offer was visible. This proposed checkpoint does not modify the live worker or either registry. It extends mean-rank-compression to nonaffine weighted sets. Not a root solution or a priority claim.

## 1. Weighted compression theorem

Let E be a binary vector space of scalar parameters, V a binary vector space, M:E -> Alt(V) linear, T an arbitrary fixed alternating form, and nu any probability distribution on E. Write A_a=M_a+T and mu=E_nu rank(A_a). Define the overlap

    w(l) = sum_a min(nu(a),nu(a+l)) = 1-TV(nu,nu shifted by l).

For 0<eta<=1 let L=span{l:w(l)>=eta}. There exists W<=V with codim W<=floor(2mu/eta) such that M_l|_(W x W)=0 for every l in L. No affine structure or size assumption on the support is required, and the rank cost does not depend on dim L.

Proof. At any current vertex space U keep the ORIGINAL weights, and restrict all forms. Pick a popular direction l for which the restricted M_l is nonzero, write D=M_l|U, d=rank D, and restrict U to U'=rad D. Put r_a=rank(A_a|U), s_a=rank(A_a|U'), delta_a=r_a-s_a>=0. The previous rank-pair inequality, since A_(a+l)|U=A_a|U+D, gives delta_a+delta_(a+l)>=d. Multiply by min(nu(a),nu(a+l)) and sum over a. The two weighted drop terms are bounded above by 2 sum_a nu(a) delta_a: in the second term change a to a+l. Therefore

    2(mu_U-mu_U') >= w(l) d >= eta d.

The vertex codimension cost of this step is exactly d. Each nonzero step lowers the dimension; when no popular direction has nonzero restriction, linearity annihilates L. Telescope and use nonnegativity of the final mean. The proof works for arbitrary real weights and does NOT replace them by uniform weights on a projected support. Rational weights give an exact integer audit.

For the shifted exceptional rank ball B_T={a:2 rank(M_a+T)<R}, uniform nu has mu<R/2, so codim W<R/eta. In the symplectic feature setup, F(exterior^2 W) lies in L^perp. The surviving symplectic quotient has dimension

    h'=dim L^perp - dim(L intersect L^perp).

If L is coisotropic it is zero, and for R/eta <= (1-epsilon)m the graph-triangle parity reduction yields a monochromatic clique Omega(m) for every pair switch. If h'<=C sqrt(m), the elementary greedy common-isotropic construction on W followed by graph Ramsey gives Omega(sqrt(m)). Explicitly, from a t-dimensional common-isotropic vertex space, extension imposes at most h' t homogeneous linear constraints, so a new point outside it exists whenever dim W>(h'+1)t. Restricting the quadratic polar to the resulting space makes it zero, and a homogeneous graph clique of at least floor(dim(space)/2)+1 gives the stated result. If the original coloring has a global constant bit it merely interchanges colors.

This strictly extends the preceding affine-flat criterion: the directions need not preserve the support exactly and the list may contain no large near-coisotropic affine flat.

## 2. Concrete obstruction at a threshold where both preceding tests fail

Take even h tending to infinity, r=ceil(h^(1/10)), E any symplectic binary h-space, and choose scalar basis e_i. On a disjoint vertex block of dimension 2r let M_e_i be nondegenerate alternating, zero on all other blocks. Pad the vertex space by zero coordinates to m=64*(2rh). Thus rank M_a=2r wt(a). Set w=floor(h/2-h^(3/5)), R=4rw+1, so B_0 is exactly the Hamming ball of radius w. It has no affine flat of dimension >w: projection onto pivot coordinates of any affine flat is surjective, so some point has weight at least the dimension. For every flat direction L inside B_0 the surviving symplectic dimension is >=h-2dim L>=h-2w, which grows faster than sqrt(m). Thus the earlier near-coisotropic flat test at T=0 does not apply.

However translation of B_0 by any coordinate vector loses exactly binom(h-1,w) points. Its overlap is 1-binom(h-1,w)/|B_0|=1-o(1): for each fixed j>=0 the ratio binom(h,w-j)/binom(h,w) tends to 1, so |B_0|/binom(h,w) tends to infinity. Every coordinate direction is eventually 1/2-popular, and they span E. Weighted compression annihilates every scalar at cost <2R<m/2, giving Omega(m) homogeneous vertices.

The earlier list-entropy condition also fails at this SAME threshold for every K,H and fixed gamma>0. Its unshifted B={a:rank M_a<R} contains the coordinate subspace of dimension 2w, so ell>=max(0,k-(h-2w)). For l=dim H<=w the projected B_0 equals H*: choose l independent images of coordinate vectors and realize every target with at most l of them. Hence the entropy deficit l-ell-log2|pi_H(B_0)| is nonpositive. For l>w we have k>w, and l-ell<=h-2w=o(k); even without subtracting the list logarithm the deficit cannot be gamma*k. This is a strict separation of the stated threshold criteria, not a claim the explicit padded block example defeats all previous approaches (it has an easy direct restriction).

## 3. Dimension/overlap tradeoff by packing

For a nonempty unweighted A subset E of density alpha, write w(l)=|A intersect (A+l)|/|A| and D=span{l:w(l)>=eta}. If eta<alpha, the quotient size q=2^codim D satisfies

    q <= (1-eta)/(alpha-eta).

Indeed choose one representative in each quotient coset. Their q translates of A have pairwise intersection less than eta|A|. Sum their indicators. Its sum is q|A| and its squared sum is <=q|A|+q(q-1)eta|A|. Cauchy-Schwarz on E gives q^2|A|^2/|E| <= that upper bound; rearrange. Taking eta=alpha/2 gives codim D<=log2(2/alpha), and the rank-cost estimate <=4mu/alpha. More importantly, constant eta can give large D for some sparse structured lists (Section 2); no density lower bound is needed to apply Section 1. Packing only gives a worst-case bound, and does not guarantee constant overlap for arbitrary sparse A.

## 4. Convolution and entropy growth: another criterion

Let X uniform on a nonempty A subset B_T, density 2^-d in E. Let nu_t be the law of the sum of t independent X's, with H_t its entropy in bits. The affine family M_a+(t mod 2)T on nu_t has mean rank <=t R/2 by rank subadditivity (using strict inequality if desired). If H_(t+1)-H_t<=1/16, then at least half the elements x in A satisfy

    TV(nu_t shifted by x, nu_(t+1)) <= 1/4.

Proof: the entropy increment is the average relative entropy in bits of these translated laws from their mixture nu_(t+1). Pinsker bounds the average squared TV by (ln 2)/2 times the increment, strictly less than 1/32; Markov gives the claim. Fix a good x0. For each good x the triangle inequality yields TV(nu_t, nu_t shifted by x+x0)<=1/2. Their differences span L of codim <=d+1 because they include at least |A|/2 distinct vectors. Section 1 with eta=1/2 gives vertex cost <=2t R and annihilates L, leaving symplectic dimension <=d+1. Thus a slowly growing convolution at a small t is a sufficient alternative to the list-repair criterion, with no large affine flat requirement. Since H_t is nondecreasing and bounded by h, such a t always exists with t<=floor(16d)+1 (sum the increments from t=1, H_1=h-d). This general bound can be too expensive for a linear rank threshold; the useful case is small t or a sublinear rank threshold. Pinsker and entropy facts are standard, not asserted as new results.

## 5. Dense but unstructured lists: December 2026 sumset improvement

An independent sufficient criterion uses the recent theorem of Kaave Hosseini, Zander Kelley and Shachar Lovett, *Improvements and barriers on the Bogolyubov--Ruzsa theorem*, submitted December 2, 2026, arXiv:2612.03344, https://arxiv.org/abs/2612.03344. Its stated results give a subspace of codimension O(log^3(2/alpha)) in 4A and O(log^2(2/alpha)) in 8A for A subset binary E of density alpha. These are their results, not ours. In particular for A=B_T of deficiency d, all forms M_l for l in 8A have rank <4R (the eight copies of T cancel). Apply the earlier affine-family compression to the subspace contained in 8A: cost <8R, residual symplectic dimension O((d+1)^2). If R<=m/16 and d=O(m^(1/4)), this proves Omega(sqrt(m)) homogeneous vertices against every switch, without requiring a flat contained in B_T or any popular direction in the original list. The analogous 4A choice costs <4R and has residual O((d+1)^3), useful for d=O(m^(1/6)). This imports a published-preprint theorem analytically, not a Lean proof of it. The abstract states the required sumset bounds; no claim about a polynomial Bogolyubov theorem.

## 6. Remaining problem

The new sufficient conditions depend on overlap span and entropy growth, not just affine flat dimension or projected list size. They handle structured sparse rank balls (even with no near-coisotropic flat), and very dense arbitrary rank balls via recent additive theory. The open regime is lists with deficiency much larger than m^(1/4), insufficient constant-overlap span even after a bounded convolution, and no useful projected list entropy deficit. A concrete next task is proving an overlap-span/entropy-deficit dichotomy specifically for rank balls of alternating matrix spaces, possibly exploiting that rank-sublevel sets are determinantal rather than arbitrary subsets of E. None of these results decides the original diagonal 3-uniform Ramsey endpoint. No original credit claim, no stock checker or READY_FOR_PUBLISH. W99 exclusions and W72 prior reconciled receipts remain untouched, as does W120.
