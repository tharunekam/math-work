# Uniform concentration of translated windows with excess signed-gap hits

Let A⊂ℕ be an ordinary B₃ set, finite or infinite, and D its positive differences. Fix a finite anchor set T⊂A of size N≥2 and diameter M, and a nonempty finite shape W⊂ℤ. Let U be the restricted pair sums of T, S=U+W, H=diam(S), f(s)=|U∩(s−W)|, K=max f, and G=|D∩[1,H]|. The anchors may be located arbitrarily far up the number line. At a center q with q+min W>0 write E(q) for the total number of hits a+p+q∈D over a∈T,p∈W and B(q) for the number of columns p with two hits. Then E(q)≤|W|+B(q). RemoteGapWindowTemplates.md proves B(q)=Σ_s f(s)1_A(q+s) at every such q.

## A finite square-sum over the entire axis

Extend the last convolution as C(q)=Σ_s f(s)1_A(q+s) to all q∈ℤ, including those without the positive-label interpretation. Set f=0 off S. Then

    Σ_{q∈ℤ} [ C(q)² − Σ_s f(s)² 1_A(q+s) ]
       = 2 Σ_{d∈D∩[1,H]} Σ_s f(s)f(s+d)
       ≤ 2G Σ_s f(s)².

Each summand on the left is nonnegative. Expand over pairs s<s′. Precisely one q has both q+s and q+s′ in A if their difference is native, and no q does otherwise. This uses the uniqueness of a nonzero directed difference in a Sidon set. The finite identity follows without subtracting infinite sums. The bound uses the elementary inequality 2xy≤x²+y² in each autocorrelation.

The diagonal at a given q is bounded by K C(q). Thus over all admissible q one has

    Σ_q B(q)(B(q)−K)₊ ≤ 2G ||f||₂²,
    |{q : B(q)≥b}| b(b−K) ≤ 2G ||f||₂²       (b>K).

There is a bound using just the diameters and the number of anchors,

    (N−1)G ≤ 2(H+M).

Indeed each d∈D∩[1,H] has its unique representation d=h−l by old sites. Pair it with every a∈T except possibly a=h. The signed value d−a=h−l−a then has h distinct from both l and a. B₃ recovers h and the unordered pair {l,a} from the value, by matching two triples and cancelling h. Hence each signed integer is charged at most twice across all proper pairs. The range [1−max T,H−min T] has exactly H+M possible integers. When H=0, G=0 directly. This proof allows a large common translation of the anchors.

## Covering all exceptional centers by short intervals

For b>K write k=ceil(b/K)≥2. Every center with B(q)≥b contains at least k high sites in [q+min S,q+max S]. Choose such centers greedily from left to right, each strictly more than H beyond the preceding selection. The resulting high-site windows are disjoint. The binom(k,2) positive gaps from each window are distinct across all windows, since each old positive gap has unique endpoints. They belong to D∩[1,H]. Thus at most

    floor(G / binom(k,2))

centers are selected. All exceptional centers are contained in the same number of closed integer intervals of diameter H, of the form [q,q+H] about the selected starts. Admissible centers are bounded below, so this greedy argument applies directly to any infinite A. If G<binom(k,2), no such center exists anywhere. This controls the number, width and total mass of clusters without estimating the absolute coordinates of the selected centers.

## Uniform large-scale estimate

Take W=[1,R] and any anchors in an interval of diameter at most LR, with L,R≥1. Fix 0<ε≤1 and suppose

    R ≥ (24L)² / ε³.

Unordered triples in T yield N³≤6(3LR+1)≤24LR. Even if N≤1 there are no excess hits. Otherwise K≤|U|=N(N−1)/2≤εR/2 and H≤(2L+1)R. For every q with E(q)>(1+ε)R one has B(q)>εR. The preceding bounds show simultaneously that

* the number of such centers on the entire positive-label half-axis is at most 48 L(3L+1)R/ε²;
* all such centers are covered by at most 48 L(3L+1)/ε² intervals, each of diameter at most (2L+1)R.

For the first inequality use ||f||₂²≤KΣf=K R|U| and (N−1)G≤2(3L+1)R. Consequently 2G||f||₂²≤(3L+1)N²(N−1)R²≤24L(3L+1)R³. Each counted center spends more than ε²R²/2. For the covering result use k=ceil(εR/K)≥2; then binom(k,2)≥k²/4≥ε²R²/(4K²), giving at most 8(3L+1)K²/((N−1)ε²R)≤48L(3L+1)/ε² selected centers.

In particular on every interval of Q admissible centers, the proportion with this fixed fractional excess is at most 48L(3L+1)R/(ε²Q), uniformly in the starting point, in A, and in the position and choice of T. Taking Q/R→∞ gives a vanishing fraction even when both window widths move. Earlier qualitative fixed-shape template limits allowed an unrestricted exceptional set as the shape and anchors varied. The argument here uses the entire collection of short old gaps and controls those exceptions uniformly.

The native companion checkers/verify_gap_window_clusters.mjs recomputes all distinct triple sums and all positive old differences in three finite rows. It validates the bilateral correlation identity, the signed padding budget and the exact selected intervals at 96 thresholds for 36 combinations of anchors and shapes. There are 5,026 above-threshold centers counted with multiplicity over the tests. The paper statement and finite native checks do not yet yield the unrestricted original zero liminf.
