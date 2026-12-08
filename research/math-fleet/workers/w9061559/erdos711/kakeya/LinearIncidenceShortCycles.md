# Exact short rainbow-cycle identity for linear row incidences

Written proof, exact finite audit, not native Lean or stock acceptance.

## Theorem

Let m rows each contain k distinct sites, let s be their union size, and suppose two different rows share at most one site. A rainbow j-cycle means a cycle with j distinct rows and j distinct sites alternating between them, counted without root or orientation. Write T and Q for the numbers with j=3 and j=4 respectively.

If s<=m, k>=16 and k^4>=C m for a sufficiently large absolute C, then

    Q + k T >= c k^8.

In particular either Q >> k^8 or T >> k^7 (absolute constants). This gives a short-cycle-only alternative; no eight-edge site-graph walk or five-cycle estimate is required.

## Exact identity (no degree assumptions)

Form the simple bipartite incidence graph (rows versus sites). Its linearity means there is no four-cycle. Let L_pq count length-four nonbacktracking paths from row p to row q, and let L=sum L_pq. Such a path has the form p,x,r,y,q with distinct vertices: a repeat would either be a backtrack or create a four-cycle. In fact

    L = sum_r sum_{x,y in row r, x != y} (deg(x)-1)(deg(y)-1).

Count ordered pairs of distinct paths with the same ordered endpoints. Put P=sum L_pq(L_pq-1). Then the exact identity is

    P = 8 Q + 4 sum_{triangle C} sum_{x a site of C} (deg(x)-2).     (1)

Proof: in two distinct paths the middle rows cannot be equal, since the intersections of each pair of rows are unique. They cannot share both internal sites (then the two middle rows share two sites). They also cannot share a site crosswise: if x1=y2, row p and the middle row of path 2 contain both x1 and x2, which are distinct. The other crosswise equality is symmetric. Therefore either all four sites are distinct, in which case the pair forms an eight-cycle in the incidence graph (four-row rainbow cycle), or just the first sites coincide, or just the last sites coincide. An eight-cycle gives exactly eight ordered path pairs (four choices of starting row, two choices of direction for path 1). If the first sites coincide, the two middle rows and the ending row form a six-cycle, with the common first site opposite the ending row. Conversely choose a six-cycle, one of its three sites x, one of the deg(x)-2 additional rows through x, and one of the two orders of the paths. The extra row is not the opposite row (otherwise it shares two sites with one middle row). This counts exactly the shared-first case. Reversal gives the same count for the shared-last case. This proves (1).

By Cauchy-Schwarz, P >= L^2/m^2 - L, including zero path counts.

## Degree truncation without a loss of cycle injectivity

Split each original site of degree h into ceil(h/k) distinct clones, partitioning its incident rows into groups of at most k. No edge is removed and linearity is preserved. The new site count is at most s+mk/k<=2m; all degrees are at most k. Iteratively delete vertices of degree less than k/8. At most (m+2m)k/8 edges are deleted, so at least 5mk/8 survive, and every nonisolated vertex of the resulting graph has degree at least k/8. Each surviving directed row-to-site edge starts at least (k/8-1)^3 nonbacktracking length-four paths. For k>=16, L >= c0 m k^4, with c0=5/(8*16^3). If k^4>=2m/c0, then L>=2m^2 and P>=L^2/(2m^2)>=c0^2 k^8/2. Equation (1), now with deg(x)<=k, yields

    8 Q_core + 12 k T_core >= c0^2 k^8/2.

A simple six- or eight-cycle in the split graph projects to a simple cycle of the same length in the original graph: adjacent sites along a row cannot project to the same site, since a row has only one edge to that original site. In a four-row cycle the only possible repeated projected sites are opposite, and then the two adjacent rows between them share those repeated sites and the intervening site, contradicting linearity. In a three-row cycle every pair of sites is adjacent. Projection is injective on cycles: each original row-site edge has one clone, so the original cycle determines the lifted one. Thus T_core<=T and Q_core<=Q. This proves the theorem with explicit (nonoptimized) constants, e.g. C=2/c0 and c=c0^2/24.

## Arithmetic application and limitations

For independently placed k-term integer progressions with distinct prime directions exceeding k-1, two rows cannot share two sites: a positive difference between common sites is divisible by the product of the two primes but is at most (k-1) times the smaller prime. More generally the same conclusion holds for distinct positive d,e with max(d,e)/gcd(d,e)>k-1. Thus every Hall-deficient such family (s<m<=n) at k=floor(n^(1/3-eta)), fixed 0<eta<1/12, must realize

    Q >> n^(8/3-8eta)    or    T >> n^(7/3-7eta).

These are actual three- and four-row cycles, with arbitrary nonzero index gaps less than k; not just formal signed relations. In a cycle, each adjacent pair of rows meets at its unique actual site. The two alternatives apply to arbitrary phases, including independent placements; no condition on their common span or absolute height is needed.

Consequently if uniform caps T=O(n^(7/3-delta3)) and Q=O(n^(8/3-delta4)) could be proved at the relevant row lengths, then matching of all such prime rows would hold at k=ceil(n^(max(1/4,1/3-delta3/7,1/3-delta4/8)+epsilon)) for any fixed epsilon>0 (within k<n, with primes greater than k-1). Small primes would require separate dyadic treatment. Those uniform caps are OPEN; there is no claimed unconditional polynomial improvement or prize solution. This is a different necessary obstruction from RainbowClosedWalkAmplification.md, using only elementary linear-incidence identities, not the external rainbow Turan theorem.

## Audit

check_linear_incidence_short_cycles.js computes path counts directly by middle rows, independently enumerates simple triangle and quadrangle cycles by row sequences, verifies (1), the Cauchy inequality, clone projection, the maximum-degree triangle bound and pruning lower bound. It includes affine-plane dense positive controls, exhaustive linear triple families on six sites (up to four rows) and signed/huge integer prime progression placements. Its finite output is in linear-incidence-short-cycles-receipt.json. This audit is not a Lean proof or an asymptotic verification.
