# Translation entropy: a universal compatibility-dimension bound

W163 research only. This sharpens and simplifies the preceding uniform mixed threshold. It applies to every subset, including the explicit nonzero direction-coboundary excess and all repeated-sum or unbalanced shapes. No Freiman rigidity or direction-edge primitive hypothesis is imposed.

**Theorem 1 (universal coding bound).** Let A be an n-element subset of a binary vector space, n>=2, t=|A+A|-1, p the number of represented direction planes, and c the dimension over F2 of direction-plane labelings whose tetrahedron sums vanish on A. For every 0<u<=1,
    c <= u n(n-1) + t/(2u-u^2).
In particular c <= 2 sqrt(t n(n-1)) <= 2 n sqrt(t).
Consequently c/p=O(n^(-1/2)) uniformly as n->infinity: every shape has compatible-label dimension negligible compared with its represented direction-plane count.

## Proof by sampled translations and one free bit per component

Extend colors on degenerate triples by zero. Fix a vertex o in A and set g(x,y)=color(o,x,y). This is a symmetric normalized pair primitive with delta g=color; the tetrahedron equations give the assertion for all triples, including those incident to o. It depends linearly on the compatible label vector.

For each nonzero translation w in D=(A+A) minus {0}, define A_w={x in A:x+w in A}. On A_w, the graph difference
    h_w(x,y)=g(x+w,y+w)+g(x,y)
has zero triangle sums, because the old direction-plane labels are invariant under simultaneous translation. Choose an anchor o_w in A_w. Hence h_w(x,y)=v_w(x)+v_w(y), where v_w(x)=h_w(o_w,x). This holds for any compatible labeling, not just direction coboundaries.

For each nonzero direction d in D, let M_d be the matching of unordered pairs {x,x+d} contained in A. Choose a set W of translations contained in D. Define a graph on the vertices M_d by joining two distinct pairs exactly when one is a translate of the other by a w in W. For a joining translation w the known bits v_w give
    g(x+w,x+d+w)+g(x,x+d)=v_w(x)+v_w(x+d).
Consequently, if all v_w are recorded and one value of g is recorded for a representative of each connected component of every M_d graph, all pair values of g can be recovered by following paths. Thus all direction labels are recovered by triangle sums. More formally this is an injective linear encoding on the compatibility space, and its bit count is
    B(W)=sum_(w in W)|A_w| + sum_(d in D) cc(M_d,W).

Now choose W by including each element of D independently with probability u. The expected first term is u n(n-1), because sum_(w in D)|A_w| counts all ordered distinct pairs of A. Order each M_d arbitrarily, indexing its vertices from 0. Every component has a first vertex which has no neighbor earlier in that order, so its component count is at most the number of vertices without earlier neighbors. For a fixed pair {x,x+d} and a distinct pair {y,y+d}, precisely the two translations x+y and x+y+d map the former to the latter. They are distinct, nonzero elements of D; for different earlier pairs these translation pairs are disjoint. Therefore the probability that vertex j has no earlier neighbor is exactly (1-u)^(2j). Summing the geometric series shows expected component count <=1/(2u-u^2) for each d. Averaging B(W) produces a deterministic choice W with the stated bound. Since t<=n(n-1)/2, u=sqrt(t/[n(n-1)]) is legal; 2u-u^2>=u gives the simpler square-root estimate. No asymptotic independence or concentration assumption is needed.

For the plane count, choose a realizing pair for each direction d. Each of the n-2 remaining vertices produces a plane containing d, and at most two vertices produce a given plane. Sum over d, counting each plane exactly three times: 6p>=t(n-2). Since t>=n-1, c/p<=12n/((n-2)sqrt(t))=O(n^-1/2) uniformly (for n>2). In particular the exact independent-label compatibility rank satisfies
    p-c >= (1-o(1)) n t/6
          = (1-o(1)) K n^2/6,
where K=|A+A|/n>=1 and the error is uniform in A. This is the key improvement over the dense-anchor argument; it also applies to sparse and exceptional shapes and does not assume a coboundary representation.

## Theorem 2: sharp uniform random-direction first-moment boundary

In V=F2^m independently sample a fair bit on every 2-dimensional direction subspace. For every fixed epsilon>0 and n->infinity, if
    m <= (1-epsilon) n^2/(6 log_2 n),
then with probability 1-exp(-Omega_epsilon(n^2)) there is no compatible n-set of ANY shape. Along dyadic n=2^d the leading boundary is sharp, by the previously verified analytic random-flat second-moment theorem (commit 18f2e4409bb095728d9534b178467affcdb31af1).

Proof: translate A to contain zero, write s=dim span A, L=log_2 n. By Green–Tao's finite-field Freiman theorem (Combin. Probab. Comput. 18 (2009), doi:10.1017/S0963548309009821, https://arxiv.org/abs/math/0703668), s<=L+C K for an absolute constant C: their error O(sqrt(K) log K) is O(K) for K>=1. By Theorem 1, p-c >= (1-o(1)) K n^2/6. Uniformly in K>=1,
    K L/(L+C K) >= L/(L+C)=1-o(1).
Thus p-c >= (1-o(1)) n^2 s/(6L). Count normalized n-sets of span s by at most 2^(ms+ns) (choose an ordered embedded basis then an ordered list of n coordinate vectors). No translation factor is needed because the old direction labels are translation invariant. Compatibility probability is exactly 2^(-(p-c)). Since s>=L and s<=n-1, summing the resulting bounds over s gives exp(-Omega_epsilon(n^2)); the shape entropy ns is lower order. At dyadic n use the previous affine-subspace second moment, whose rank is p-c=(n-1)(n-2)/6-(n-1-d). This proof handles growing shapes and all dependencies. The theorem does not assert a sharp nondyadic existence threshold.

A one-dimensional independent graph lift of an independent old direction template is exactly an independent uniform direction template in dimension m+1: planes contained in the old hyperplane carry the old independent bits; each other plane contains precisely two distinct height-one vectors and is identified with the corresponding graph edge. Hence Theorem 2 simultaneously rules out EVERY mixed and unmixed witness of size n, including all unbalanced splits, below the same leading boundary. The earlier balanced joint theorem is subsumed. In particular no counting of split shape families is needed in that joint model.

## Theorem 3: uniform graph-only possible-pattern threshold for balanced splits

Let A,B each have size r in F2^m, with arbitrary shapes, and let G be an independent fair graph (the old template is allowed to be chosen after seeing it). With probability 1-exp(-Omega_epsilon(r^2)), no balanced compatible mixed witness of size 2r exists for any old template if
    m <= (1-epsilon) r^2/(2 log_2 r).
This is sharp along dyadic r by the earlier locally switched-Cayley affine-flat graph-only theorem. The quantifier allows all old template values to be chosen adaptively and does not restrict their distribution.

Proof: normalize the lower and upper sets independently, S=A+B, N=|S|=Kr, s=dim span(A union B), L=log_2 r. Image graph edge count E satisfies 2E>=N(2r-1)-r^2, and for fixed old labels the graph assignments compatible on the image graph form at most one cut orbit of size 2^(N-1); see uniform-mixed-threshold for the complete direct argument. The dimension c_old of old assignments on the union of represented planes compatible on both sets is <=c_A+c_B, since restriction to the two label sets is injective. Ruzsa's triangle inequality (the elementary fixed-representation injection in the preceding note) gives |A+A|,|B+B|<=K^2 r. Theorem 1 therefore gives c_old<=4K r^(3/2), uniformly even for unbounded K. The graph-only negative log probability is at least
    E-N+1-c_old >= (K-1/2)r^2-(3/2)Kr+1-4K r^(3/2).     (1)
For K>=3/2 this is uniformly >=(1-o(1)) r^2(s+1)/L: for bounded K, apply Green–Tao to A union B to get s=L+O(1); for divergent K, the elementary cross-sum cube-edge estimate from the preceding note gives s<=L+(K/2)log_2(Kr)<=(K+1)L and (1) gives the ratio. If K<3/2, the elementary common-subgroup theorem from the preceding note gives S a subgroup, s=log_2 N=L+O(1), E=N(N-1)/2. Thus graph-only cost >=(1/2-o(1))r^2(s+1)/L by the same c_old bound. The counting of normalized pairs and relative shifts is <=2^[m(s+1)+2rs]. Sum the union bound as before. This resolves the formerly open intermediate bounded-cross-doubling graph-only regime as well as high-doubling arbitrary balanced shapes.

The graph-only statement cannot extend uniformly to all unbalanced split sizes with no old-template restriction: if B is a singleton and A is an affinely independent simplex, each old direction plane on A corresponds to a unique triangle. For any graph on its image, assign each old plane the triangle sum of that graph; mixed triangle labels are the graph edges and the full labeling is a triangle coboundary. Such a witness exists for any graph whenever m>=|A|-1. This distinguishes the joint random model, where old labels are genuinely random, from adversarial old-template selection.

## Implications and limitations

The elementary translation coding bound removes the apparent combinatorial freedom from compatible old labels even in dense non-Cayley or non-coboundary configurations: the dimension is always negligible relative to the number of represented planes as the set grows. It rules out improving the leading independent-direction random-model boundary by intermediate additive shapes. It does NOT decide whether exceptional dependent templates can avoid large compatible sets at m/k^2 unbounded, nor does it settle the ordinary diagonal 3-uniform Ramsey exponent. The prize root remains open. The next mathematical focus should be deterministic exceptional-template constructions or obstructions, not further independent random first-moment shape classifications.

Prior art: Green–Tao's finite-field Freiman theorem is used explicitly; the coding proof uses elementary triangle coboundaries, random thinning and component representatives. Related random Cayley graph set-counting literature includes Conlon–Fox–Pham–Yepremyan arXiv:2412.21194; no theorem from that paper is needed here. No claim of external originality, no root submission. The supplied Lean candidates check the parity and path-reconstruction core only, not the entropy/counting theorem. Exact GF(2) audit checks the encoder injectivity on the entire compatible space, not only random label examples; exhaustive masks verify the expected-count identities at probability 1/2.
