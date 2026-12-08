# Degree-splitting amplification of rainbow arithmetic closed walks

Written deduction using a published homomorphism inequality; not Lean or stock verified. No claim of unrestricted polynomial improvement.

Let the row family and labelled gap multigraph be as in RandomGapRainbowCycles.md: m distinct positive directions <= n, k>=8 sites per row, s union sites, G={ceil(k/4),...,floor(k/2)}, g=|G|. Each (d,t,i), t in G and 0<=i<t, joins positions i and i+t on row d. Let W_(2r) count ROOTED ORIENTED closed walks of length 2r in this multigraph with all row labels distinct (vertices may repeat). Delta=max_{h<=nk} tau(h), or Delta=1 for distinct primes > k. For r>=2:

    if mk >= 256 r^2 Delta s^(1+1/r), then
    W_(2r) >= (1/2) (m k g/(4 Delta s))^(2r).                (1)

This improves the scaling of the preceding random-gap simple-cycle lower bound for the different object W. It is important not to identify W with simple cycles.

## Graph amplification

For any properly edge-colored simple graph with s vertices and E edges set a=2E/s. Assume a>=128 r^2 s^(1/r). Replace each vertex of degree h by ceil(h/D) clones, D=ceil(a), partitioning its incident edges into groups of size at most D. Keep isolated vertices as single clones. The two endpoint partitions are chosen independently; each original edge joins its uniquely assigned pair of clones. The resulting simple properly colored graph H has E edges, v<=s+2E/D<=2s vertices, and max degree <=D<=2a. The projection is bijective on edges, so every rooted oriented walk in H is determined by its projected oriented edge sequence (including original starting vertex). In particular the projection injects nondegenerate closed walks into rainbow closed walks of the original graph. The projection may repeat original vertices.

Write T=hom(C_(2r),H), S=hom(S_r,H)=sum_x deg(x)^r. For symmetric adjacency matrix M, T=tr(M^(2r))>=lambda_max(M)^(2r)>=(2E/v)^(2r)>=(a/2)^(2r), using the all-ones Rayleigh quotient. Also S<=2s(2a)^r.

Use Lemma 2.1 in Kim, Lee, Liu and Tran, Rainbow Cycles in Properly Edge-Colored Graphs, Combinatorica 44 (2024), 909-919, https://doi.org/10.1007/s00493-024-00101-7 . In its notation U is the number of closed walks with v_0=v_2 and B the number with a repeated vertex (other than closure) or repeated color. The two inequalities T <= (T/U)^r S and B<=4r^2 U give

    B/T <= 4r^2 (S/T)^(1/r)
        <= 4r^2 2^(3+1/r) s^(1/r)/a <= 1/2.

If U=0 the second inequality already gives B=0. Thus at least T/2 >= (a/2)^(2r)/2 nondegenerate rooted walks of H project injectively to rainbow closed walks. This deduction requires only the published lemma, not any unproved rainbow simple-cycle supersaturation theorem.

## Gap sampling

Choose independent uniform t_d in G for each row. Retain its t_d disjoint edges, and collapse parallel edges deterministically. This leaves a properly edge-colored simple graph on s sites with E>=mk/(4 Delta) edges, as proved directly in RandomGapRainbowCycles.md. Thus a>=mk/(2 Delta s), and the hypothesis in (1) permits the graph amplification. Every fixed rainbow rooted oriented labelled closed walk in the full graph survives gap selection with probability g^(-2r), and collapse can only reduce that probability. Comparing expectations yields (1).

For distinct primes >k the ordered distinct prime directions and signed gaps of such a walk determine at most one realization: its starting vertex is the unique intersection (if any) of the first and last rows, since two prime rows intersect at most once. The remaining vertices and edges are then forced by signed increments. The relation sum_i sign_i t_i d_i=0 follows by telescoping. Repeated original vertices are allowed; this arithmetic uniqueness does not rely on simplicity.

## Consequences for Hall and modular expansion

For a deficient prime subfamily s<m<=n, either k<256 r^2 n^(1/r), or W_(2r)>=c_r k^(4r), since g>=k/8. At r=4 and k=floor(n^(1/3-eta)), 0<eta<1/12, this forces W_8 >> n^(16/3-16 eta), improving the exponent of the previous simple-cycle obstruction for the broader closed-walk count. A uniform upper bound W_8=O(n^(16/3-delta)) for a hereditary family of rows (uniform at the proposed length k) would imply matching with k=O(n^max(1/4,1/3-delta/16)), taking a sufficiently large constant. For general integer directions, Delta=n^o(1) in polynomial k,n, so any fixed positive epsilon loss in the sufficient exponent absorbs it.

An upper bound can instead use simple cycles. Let R_j count unoriented simple rainbow j-cycles of the full labelled multigraph. Every rooted oriented rainbow 8-walk is either simple, or has a repeated vertex allowing a split into two closed rainbow subwalks of lengths 3 and 5, or 4 and 4. Neither part can have length 1 (no loops) or 2 (in the prime case, no parallel edges; in the general case parallel edges can have different colors). For primes each part is simple: a repeated vertex in a walk of length <=5 would require two pieces of length >=3. Thus

    W_8 <= 16 R_8 + 8*(6*10*2 R_3 R_5 + 8*8 R_4^2).

The factor 8 permits rotating to a splitting vertex; each oriented rooted simple j-cycle has 2j representations. This overcounts intentionally and does not require the cycles to meet in exactly one vertex. Hence a deficient prime family forces at least one of R_8, R_3 R_5, R_4^2 to be >> k^16. The decomposition claim is restricted to the prime case (or no parallel edges). No such uniform cap on these quantities is proved here. The integer theorem applies to modular counterexamples after the gap lift, with its stated modulus hypothesis.

The finite checker separately audits splitting, proper coloring, projected-walk injectivity and the simple-cycle decomposition inequality. It does not verify the cited homomorphism lemma or the asymptotic theorem in Lean.