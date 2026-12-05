# A finite, effective rank-flattening estimate

This proves the sublinear maximal-slope conclusion of [TypicalRankGaps.md](TypicalRankGaps.md) directly from the exact integer B₃ property. The estimate applies on any finite band of scales and gives a computable bound on the exceptional frequency. No passage to stationary measures is required.

Fix a,D,λ,η>0 with a≤D and η≤1. Suppose a n³≤f(n)≤D n³ for all sufficiently large ranks of a strictly increasing positive integer B₃ enumeration. At a dyadic N=2^k, use the N/2 starting ranks N/2≤i<N. For a prescribed positive cap r_N≤N, call k bad if more than ηN/2 of those starting ranks admit an m with

    1≤m≤r_N,   i+m≤N,   f(i+m)−f(i)>λ m N².

The following constants depend only on a,D,λ,η. There are positive c_*, an integer C≥1 and an integer M≥1 with this property. For q≥0 put F_0(q)=0 and, successively,

    F_(u+1)(q) = F_u(q) + C+1 + q·2^(F_u(q)/3)    (0≤u<M).
    W(J) = inf{q≥0 : F_M(q)≥J+1}.

In any band of K consecutive sufficiently late exponents, choose any integer

    1≤J≤min(K, min_{k in band} floor(log₂(N/r_N))).

When W(J)>0, the proportion of bad exponents is at most

    5(3K+J+1)/(K c_* W(J)).

In particular W(J) increases without bound. For every r_N=o(N) this proves upper Banach density zero. For r_N≤N^(1−ε) one may use J=floor(ε√K) in arbitrary long bands after dropping at most ceil(√K) early exponents, with ε≤1. When the starting exponent is at least K one may take J=floor(εK). This explicit inverse tower is a weak rate.

## Extracting a large actual subfamily with bounded histogram density

On a bad scale, greedily choose the least uncovered bad i and one witnessing length m, then discard all bad starts in [i,i+m). The selected rank intervals are disjoint; their union contains at least σN ranks, σ=η/2. Let S be the **actual f-values of all ranks in that union**, with normalized values y/T, T=N³. Its cardinality is between σN and N. The continuous value spans from f(i)/T to f(i+m)/T of the selected blocks have disjoint interiors, and each span exceeds λ m/N. For any half-open value interval I of length h, at most two of these ordered spans meeting I have parts extending outside it (an endpoint-only intersection contributes no counted rank unless a starting endpoint is in I). The blocks wholly inside I contribute at most Nh/λ ranks in total. The boundary blocks add at most 2r_N. Consequently

    #(S/T ∩ I)/N ≤ h/λ + 2r_N/N.

Here S/T denotes the normalized values; the slightly longer spans include each block's right endpoint even though only the preceding m ranks are selected. This construction preserves distinct exact integers for the later injection.

At levels j=0,...,J let g_j be the dyadic histogram of the empirical measure N^(-1)Σ_{y∈S}δ_(y/T), with bin width h_j=2^(-j). On each bin its integral equals the normalized number of selected points in that bin. Since h_j≥r_N/N, 0≤g_j≤B=1/λ+2. Its mass is at least σ and at most 1, and its support lies in [0,D+1]. Therefore its squared L² norm E_j satisfies

    e=σ²/(D+2) ≤ E_j ≤ B.

The energy is nondecreasing, with ||g_j−g_l||₂²=E_j−E_l for l≤j, by averaging on each coarser bin.

## Signed representations on an interval of stable histogram energy

Let τ=e²/(64B). Partition 0,...,J into consecutive nonempty blocks by starting at l=0 and starting a new block at the first later j with E_j>E_l+τ, then continuing by the same rule. There are at most M=2+ceil(B/τ) blocks. Within a block every fine level j has ||g_j−g_l||₂≤√τ. For a translation 0≤t≤h_l/4, retaining only the overlap of each coarse bin with its own translate gives

    ∫g_l(u)g_l(u+t)du ≥ (1−t/h_l)E_l ≥ 3e/4.

The integrals with g_j in place of both copies of g_l differ by at most 2√(Bτ)≤e/4, using translation invariance and Cauchy–Schwarz. Thus the fine histogram autocorrelation is at least e/2 for every such t.

Choose constants 0<α<β<min(1/4,a/16) so that the number of original A-points x in [α h_l T, β h_l T] is at least c₁ N 2^(-l/3) for all large N, uniformly in l≤J. This follows by subtracting the upper counting bound at α h_l T from the lower bound at β h_l T. For example the eventual a n³ and D n³ envelopes give upper density constant 2a^(-1/3) and lower constant (1/2)D^(-1/3), and α can be chosen after β to preserve half the lower term. Uniformity follows since h_l T≥N². Choose C with 2·2^(-C)<α.

For j in this same block satisfying j≥l+C, put H=h_j T, a positive integer. For each such actual x the fine autocorrelation at t=x/T is ≥e/2. Expanding the histogram into the boxes of the original points shows that one ordered pair y,z∈S contributes at most 1/(N²h_j) to the autocorrelation, and its contribution vanishes unless |x+y−z|≤2H. Therefore each x gives at least (e/2) N²h_j actual ordered pairs. Because x≥α h_lT>2H, all these pairs satisfy y<z. Also x≤β T<aT/8≤y. Thus these are genuine sorted rows x<y<z. In total the bad scale supplies at least

    c_* H·2^(-l/3),    c_* = c₁ e/2,

rows with signed values in [−2H,2H]. In an integer B₃ set the map (x,y,z)↦x+y−z on sorted rows x<y<z is injective: cross-multiply to an equality of triple sums, use equality of the multisets, and first identify the larger, subtracted entries. This is formalized in [CubicWindowPacking.lean](CubicWindowPacking.lean). Each y comes from the half-open rank shell [N/2,N); these shells partition all participating y ranks as k varies. Hence all rows from different scales at the same H are different and share a budget of 4H+1 integers.

## Counting levels and common integer windows

For a fixed bad scale let Q be the sum of the weights 2^(-l/3) over the fine levels satisfying j≥l+C in their corresponding block. A block starting at l can have length at most C+Q·2^(l/3). By induction on its successive starting levels this implies J+1≤F_M(Q), also when there are fewer than M blocks. In particular Q≥W(J).

Summing the signed-row count after division by H, for each common integer exponent s=log₂H=3k−j the available sum is at most (4H+1)/H≤5. The exponents s from a band of length K and 0≤j≤J occupy at most 3K+J+1 integers. Summing and using Q≥W(J) proves the displayed count.

For r_N=o(N), fix J arbitrarily large first. The bound on r_N/N holds for every exponent above some k_J. Dropping these finitely many early exponents from an arbitrary long interval costs at most k_J/K in its proportion. Let K and then J grow. This gives zero upper Banach density. For the polynomial cap, discarding exponents below ceil(√K) costs at most ceil(√K) entries and yields the explicit choice stated above. The proof involves only the observed ranks and the earlier counting bound down to absolute values of order at least N². It therefore applies unchanged to a finite B₃ prefix whenever those counting and growth bounds hold on the ranges used.
