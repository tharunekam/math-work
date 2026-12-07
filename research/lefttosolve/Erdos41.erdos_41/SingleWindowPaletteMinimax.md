# The sharp width of the signed-gap minimax game

Let T be N≥2 distinct sites of an infinite ordinary B₃ set A, with positive weights w_a, and let D be the full positive difference set. A label t>0 hits a∈T when a+t∈D. Write d=max T−min T. For a finite probability law on labels, score the anchor a by w_a times its hit probability.

The unrestricted optimal worst-anchor score

    V=min(min_a w_a, 2/Σ_a(1/w_a))

is attained by a law supported on at most N labels inside a single interval of diameter d, arbitrarily far out. All used labels share a single genuine high site h∈A and hit exactly two distinct anchors, on opposite sides of the same weighted median. This improves the freely spaced realization in SharpSignedPaletteGame.md. Distinct sites at the two ends of the median cut may equal the median value, but the two anchors of any individual label are distinct.

Start with target marginal probabilities V/w_a. Their sum is at most 2, and each is at most 1. Increase some coordinates to obtain p_a≤1 with total 2; the total spare capacity is sufficient since N≥2. Lay consecutive half-open intervals of lengths p_a in increasing order of a on [0,2). For uniform u∈[0,1), take the two anchor names at u and u+1. These are different since no interval has length greater than one. Each anchor a occurs with probability p_a. There is a site m (the last anchor on the lower half) such that all selected pairs a≤b satisfy a≤m≤b. Consequently

    m+min T ≤ a+b ≤ m+max T.

There are at most N positively weighted pair types: the pair is constant between the endpoints of the N original intervals reduced modulo one, including zero. Choose h∈A above any desired cutoff plus 2max T. For each pair use t=h−a−b with its assigned probability. The positive-column cancellation theorem gives exactly the designated two hits. Different unordered pairs have different sums by the Sidon property, and all labels lie in [h−m−max T,h−m−min T]. Every anchor has score at least V, and the two incidence upper bounds in SharpSignedPaletteGame.md prevent any strictly better minimum. Singleton T uses one positive label t=h−2a.

## Sharpness and a discontinuity

Take three distinct equally weighted anchors u<v<w. On all sufficiently distant translates of any integer interval of diameter strictly less than w−u, the best possible worst-anchor hit probability is at most 1/2. At diameter w−u it is exactly 2/3 on arbitrarily distant translates.

Indeed the fixed-width template theorem of RemoteGapWindowTemplates.md says that if such a translate has a double-hit column, all its columns on every sufficiently distant translate with a double are given by a single high-site template. Its three possible double masks correspond to the pair sums u+v, u+w, v+w. They span w−u. Any shorter interval therefore misses one pair of anchors, say a,b, from all double masks; then Pr(hit a)+Pr(hit b)≤1. If no double occurs at all, the same bound holds. There are finitely many integer diameters below w−u, so the assertion can be made uniform across all shorter choices. At full width the three pair labels of one high site, each with probability 1/3, attain 2/3. Moreover, when the available diameter is at least min(v−u,w−v) but less than w−u, two double masks sharing one anchor and corresponding to the two closest sums attain 1/2 cofinally. Thus the jump can persist even when one uses arbitrary real weights on all permitted columns.

## A single-high-site unweighted certificate for the original zero condition

For positive anchors T the simple once-per-vertex pairing used in the counting converse can likewise be put in a single interval of diameter d. When N is even, split the ordered anchors into equal lower and upper halves and pair across. When N is odd, pair the two equal halves outside the middle site and assign the middle site m the singleton t=h−2m. Every group sum is in m+[min T,max T], also for even N with m the largest lower-half anchor. All labels are distinct, and each anchor hits exactly once. Thus a uniform set of ceil(N/2) positive labels, all derived from the same h, suffices.

In particular the zero liminf for m(X)=|A∩[1,X]| is equivalent to the following property of an infinite ordinary B₃ set. For every integer L,n≥1 there exist s≥n, a finite nonempty set P of labels, and an arbitrarily high shared h∈A, such that, with T=A∩(s³,Ls³], every a∈T satisfies a e_P(a)³≥|P|³. Whenever T is nonempty, one may require that P is obtained by the preceding median pairing at h, that every anchor hits exactly once, and that P fits into an interval of diameter max T−min T. More formally s and the grouping are chosen first, and every sufficiently high h∈A works. If T is empty use any singleton positive palette and the requirement on anchors is vacuous.

For the forward implication choose arbitrarily large X with m(X)=o(X^(1/3)); putting s=floor((X/L)^(1/3)) along that sequence makes |T|≤2s for large X. The median pairing has |P|≤s, hence each a∈T obeys the desired inequality. For the reverse implication one can use the all-palette characterization in SharpSignedPaletteGame.md. Equivalently, for the restricted median test with nonempty T, its one-hit requirement implies min(T)≥ceil(|T|/2)³. If the original liminf were positive, the multiscale harmonic weight argument in that note gives an L so that the all-palette inequality is strictly violated at some anchor on every sufficiently large scale, including these medians. This equivalence supplies finite structured witnesses when the original conclusion holds; it leaves open their required existence for every ordinary B₃ set.

The independent exact-rational checker evaluates the true native differences for 96 finite weighted families. It tests the two halves at 33,273 uniform atomic sample points, the common high site, exact support size and width, all marginal probabilities, both minimax branches, and the three-site sharp jump example. See checkers/verify_single_window_palette.mjs and receipts/single-window-palette-native.json.
