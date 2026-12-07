# Two choices at every node of an exact integer substitution

Under the finite critical block hypotheses below an ordinary B₃ row contains complete depth-h trees in which every node has two disjoint triples of children. The two triples give adjacent positions at a single prescribed-step multiple, chosen once for an entire level. Every site in the forest, including leaves from different roots, is distinct. The number of palette entries per level is linear in h; the bound is independent of the size of the ambient row.

## A robust fixed discrepancy in the old triples

Let F be an m-site B₃ row, m≥6. Its strict triple sums form a set U of size a=binom(m,3)≥m³/27 in an integer interval of L sites. Suppose L≤C m³, with C≥1. Set K=ceil(162C)+1. For any prescribed integer s≥1 with Ks≤L there is a d=js, 1≤j<K, such that

    #{(X,Y): X,Y disjoint 3-subsets of F, sum(Y)−sum(X)=d}
        ≥ a²/(12L) − 2m².

Indeed partition the interval by blocks of length Ks and by residue modulo s within each block. The number of occupied cells is at most L/K+2s≤3L/K. Cauchy–Schwarz gives at least (Ka²/(3L)−a)/2≥Ka²/(12L) pairs in a common cell, as K≥6L/a; partition their positive differences among fewer than K allowed multiples. Each unordered pair of triple-sum values gives one oriented pair of unique strict triples for its difference.

Pairs sharing two sites number ≤m²: after cancellation the remaining two sites form the unique directed pair with site difference d, by Sidon uniqueness. For pairs sharing just one site, first remove that common vertex. There are at most m proper disjoint comparisons between two unordered pairs with the resulting prescribed difference d. To see this, fix the smaller site a of the first pair. Two representations (a,b;c,e),(a,b′;c′,e′) give b+c′+e′=b′+c+e, whence b=b′ by ordinary B₃ and b∉{c,e}. The second pair is then unique by B₂. There are only m choices for the removed common vertex, proving the stated error.

For all sufficiently large m depending only on C this supplies ηm³ six-distinct representations, where η=1/(18000C) suffices. Each site participates in ≤2 binom(m−1,2)≤m² of them: choose its other two vertices on its side; the opposite triple is uniquely determined. The same d therefore retains at least η m³/2 representations after deleting any ηm/2 old sites. The unit-step finite model below attains this conclusion specifically with d=1.

## Building the forest from arbitrarily prescribed high roots

Let F₀,…,F_h⊂A be disjoint blocks. For simplicity assume the above common constant C and minimum size hold in all old blocks. Choose each d_i from the preceding lemma on the original F_{i−1} using any admissible prescribed s_i, before choosing the root set or any child. Let B_i bound the number of possible integers in F_i+3F_{i−1}, and assume B_i≤D|F_{i−1}|³. Take arbitrary k distinct terminal roots C_h⊂F_h with

    6·6^(h−i) k ≤ η |F_{i−1}|/4        (1≤i≤h).

We may forbid up to η |F_{i−1}|³/4 of the old pairs (X,Y) separately at each new target. At each level reserve all previously used old sites; even completing every possible target would reserve at most ηm/4 sites. After deleting these and the target-specific prohibitions, at least ηm³/2 valid pairs remain for each unfinished target c. For c the values t=c+sum(X) are all distinct, since both X and its assigned Y are determined by the first sum. Averaging among B_i possible values t gives a fixed t hitting at least η/(2D) of the unfinished targets. For each hit there are disjoint X,Y with

    c+sum(X)=t,          c+sum(Y)=t+d_i.

The X triples for different targets at this t are pairwise disjoint by B₃ cancellation, as are the Y triples at t+d_i. Thus each participating old vertex has degree at most two in the family of six-site supports. The target conflict graph has maximum degree six. Greedy selection retains at least one seventh of the hits, all with mutually disjoint supports. Permanently reserve those sites, then repeat with the still-unfinished targets. Every round completes at least ρ=η/(14D) of its unfinished targets.

After S rounds per level, discard roots containing any unfinished node at that level. They number at most exp(−ρS)6^(h−i)k. Over all levels S=ceil((h log 6+log(1/ε))/ρ) therefore retains ≥(1−ε)k of the originally prescribed roots. Alternatively S=ceil(log(6^(h−1)k+1)/ρ) finishes every one. Per level all pairs of totals come from at most S pairs (t,t+d_i) from the same difference. Every level has 6 times as many distinct vertices as its predecessor towards the root, not merely disjoint triples inside individual nodes.

For a candidate with fixed positive lower cubic density, use the physical blocks from MultilevelTernarySubstitutions.md. C,D,η,ρ then depend only on the lower density and the fixed block ratio R. Writing n=T₀^(1/3), one may choose k of order n/6^h. In particular h≤(1−ε)log₆ n allows polynomially many roots and polynomially many distinct leaves per root. Leaf availability itself limits k≤|F₀|/6^h; a fixed positive fraction of the whole terminal block for h→∞ would be impossible for these disjoint forests. No unconditional density contradiction results from ignoring this budget.

## Equal sums on Hamming slices

For an individual terminal root choose the first alternative at all but its last expansion. There are then exactly b=3^(h−1) bottom parents. Each bottom parent has a choice of two disjoint triples whose sums differ by the same d₁. Switching any fixed number j of parents therefore gives exactly binom(b,j) distinct 3^h-element oldest subsets with identical integer sum. Choices across different roots are supported on globally disjoint sites. Taking j=floor(b/2) yields exponential multiplicity. This step uses the common numeric d₁ alone; different bottom parents can use different t palettes.

## Which short relations can the two-choice pattern force?

The collection of all four-vertex stars is still a hypergraph with forest incidence graph. At an internal site its inbound star and both outgoing alternatives meet, and every other fresh child occurs first in just one of these stars. For such a finite forest even the numerical values of all star sums may be prescribed, up to a single common translation of site labels, provided intersecting stars have unequal prescribed totals. Indeed the unit pivot argument in ColoredHyperforestSumRealization.md gives integral parameters. Any identity of two three-term sums on its affine solution space has integer star coefficients b and Σb=0 by equal total cardinalities. Its boundary has ℓ¹ at most six. The incidence inequality ≥2Σ|b|+2max|b| forces exactly two opposite unit coefficients in any nontrivial such relation. The corresponding edges would have to intersect and have the same prescribed total. With that excluded, generic integer free parameters avoid all accidental three-sum equalities. Thus two pairs of globally consecutive totals alternating with depth, (T,T+1) and (T+2,T+3), already realize every finite doubled forest on actual integers, with d=1 everywhere. This first realization alone does not control the cubic span.

## An optimal cubic-diameter finite model with unit discrepancy at every level

There is an absolute C′ such that for every k,h≥1, a B₃ row of diameter ≤C′(k6^h)³ realizes k full doubled trees, all vertices disjoint, d_i=1 at every level, and O(h) paired totals per level. No order among physical levels is claimed in this cubic bound. Shifting whole levels by iL for L larger than three times the donor diameter imposes physical order at diameter O(h(k6^h)³), preserving the unit discrepancy and preserving B₃ by reduction modulo L.

Take a q-site cubic-span B₃ donor as in SharpGrowingCubeRootTolerance.md, choosing q a prime sufficiently large compared with the total number of desired forest vertices but at most a fixed absolute multiple of it. Embed it in a prime cyclic group of order p comparable to q³ and larger than its three-sum diameter. This preserves B₃ modulo p. Apply a uniformly random nonzero unit to all sites and take their standard representatives. Every ordered pair of disjoint three-element donor subsets has a nonzero modular difference between its two sums; for EACH such pair exactly one unit sends that difference to 1. (Different pairs need not have different differences.) At a successful unit its ordinary difference is 1+jp with |j|≤3. Lift each site independently by zero or p, each with probability one half. For each disjoint pair there is at least one of the 64 assignments on its six sites that cancels j, because the difference of the two groups of three bits ranges from −3 to 3. By linearity of expectation there are some common unit and lifts with at least

    binom(q,3) binom(q−3,3) / [64(p−1)] ≥ c q³

actual six-distinct unit pairs, for a universal c>0 for large q. The lifted row lies in [0,2p) and remains B₃ by reduction. Each individual site participates in at most q² of the successful pairs, as before. Thus reserving ≤c q/4 sites over ALL levels leaves a positive constant times q³ unit pairs throughout.

Start at 2k roots and apply the same backward construction reusing the entire donor, reserving all sites chosen anywhere. Insist that none of the original roots or used internal sites can reappear as fresh children. Choose q so the total size of 2k complete candidate forests is ≤cq/4, which requires q only an absolute multiple of k6^h. The number of possible t is O(q³) uniformly at every depth, so the successful fraction ρ stays bounded below by an absolute constant. With S=O(h) rounds per layer retain at least k full roots. All the numerical unit equalities hold on the resulting genuine integer row. This finite model exhibits the same common discrepancy and linear palette growth even at cubic total diameter; controlling *all* rank prefixes through increasing physical scales remains an additional arithmetic requirement.