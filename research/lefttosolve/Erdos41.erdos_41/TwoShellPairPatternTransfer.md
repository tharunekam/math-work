# Exact transfer of short pair-sum patterns between prescribed shells

Let A be a B3 set in the integers (unordered triple sums, repetitions allowed). Let P and Q be disjoint finite sets of sites in A. Write U and V for any selected sets of strict pair labels from P and Q, respectively. A strict pair label is a+b with distinct endpoints; it determines its unordered pair by B2. This note proves a necessary condition on a hypothetical positive lower cubic density. It does not prove the Erdős liminf is zero.

## Aligned cells

Fix positive integers H and s. Put every (p,q) in U×V in the cell indexed by

    (q-p, p mod s, floor(p/(Hs))).

Write B for the number of nonempty cells, M=|U||V|, and m for a cell size. In a cell all q equal p+Δ for one Δ. **All 4m underlying sites are distinct.** Indeed, if two early pairs share x, write their labels as x+a and x+b. Their late labels q,q' would satisfy q-a=q'-b. For a B3 set, a signed label c+d-z with z outside the pair uniquely determines z and the unordered pair: equality is a triple collision after cross addition, and the outside site has to occur on the other added side. Here both early partners are outside the late pairs. Thus a=b, the early labels agree, and both items coincide. Interchanging early and late proves the other assertion; P and Q are disjoint.

If L is the set of early labels in a cell then the map

    {0,Δ} × L × A → Z,   (d,p,a) ↦ d+p+a

is injective. Its first two coordinates identify distinct labels of pairwise site-disjoint pairs. Equality after adding sites forces equality of the pairs: two disjoint pairs cannot both be contained in a three-element multiset. In particular a cell of size m is an exact same-shape configuration on two prescribed shells, with m distinct marks on each copy. The early labels have one residue and span less than Hs.

## Counting multiplicity without counting any occurrence pair twice

Order a cell by increasing early label. Every choice of three items yields early and late copies of one shape {0,su,sv}, with 0<u<v<H. The origins of the two copies determine Δ and the cell, and the shape then determines the three items. Thus the total distinct occurrence pairs obtained equals T=Σ binom(m,3). If M≥8B then cells of size at least 4 carry at least M/2 items. Since binom(m,3)≥m³/24 on these cells and Σ m³ ≥ (Σ m)³/B² by convexity,

    T ≥ M³/(192 B²).

For each shape define ν_P(u,v) as the maximum number of six-site occurrences in U which use pairwise disjoint site supports across all the occurrences. Define ν_Q likewise, using V. For fixed shape and fixed one of the three roles, a site x in the corresponding pair determines the origin of a proper occurrence. In fact write this pair as x+a and any other role as c+d; their fixed difference determines c+d-a once x is specified. The signed uniqueness above identifies a because distinct roles have disjoint supports. Consequently x lies in at most three proper occurrences of a shape (one per role). Each occurrence meets at most twelve other occurrences. A greedy disjoint subfamily retains at least 1/13 of all proper occurrences. This gives

    Σ_{0<u<v<H} ν_P(u,v) ν_Q(u,v) ≥ T/169.

The same conclusion allows prescribed site or pair deletions by using the surviving U,V throughout.

## Quantified separated scales

Suppose now A⊆N has |A∩[1,N]|≥c N^(1/3) eventually. Triple counting gives |A∩[1,N]|≤C N^(1/3) for an absolute C and large N. Choose a fixed geometric ratio R large enough in terms of c,C. The disjoint shells [X,RX), X=R^j, contain ≫_c X^(1/3) sites. A retained fraction bounded away from zero in a shell still gives ≫X^(2/3) strict pair labels. Constants below may depend on these fixed parameters. For X≤Y, Hs≤X, early/late pair labels from shells at X,Y give

    B ≪ Y · s · (1+X/(Hs)) ≪ XY/H,
    M ≫ (XY)^(2/3),                 M/B ≫ H/(XY)^(1/3).

Now take integer s≤H^(1/10), all early shell starts in [H^(11/10), H^(6/5)] and all late shell starts in [H^(8/5), H^(17/10)]. There are ≫log H eligible starts in each band. For every such ordered shell pair there is a cell of size ≫ H^(1/30), and Σν_Pν_Q ≫ H². This follows from the preceding displays, including M³/B² ≫ H². Summing over all prescribed shell pairs yields ≫ H²(log H)² disjoint-matching products, counted with their shell indices. It does not assert that one fixed shape occurs in logarithmically many different shells.

All late copies can simultaneously have physical and stride holes. Put K=floor(H^(21/20)). Discard any late label v with v-z in [-K,K] or in s[-K,K] for some z in the entire A. A witness cannot be an endpoint, because the other endpoint is at least Y>sK for large H. Signed uniqueness bounds the number of different discarded labels by the size of this palette, at most 4K+2 in total. This is o(Y^(2/3)) uniformly since 21/20<16/15. The lower bounds therefore hold with these global holes, and after any positive-fraction thinning of sites in each chosen shell. The counting result is a consequence of B3; its sufficiency for an unrestricted root argument is not established.

The accompanying BigInt enumeration checks endpoint disjointness, the direct-sum map, uniqueness of shape correspondences, the three-role degree bound and matching losses. A planted, physically separated 32-site B3 row gives one eight-item cell, all 56 three-item correspondences and 512 distinct readouts. The receipt records exactly which finite rows and equalities were tested.
