# An infinite fixed coloring attaining the ordinary and rainbow unit-shift limits

There exists an infinite positive integer B₃ sequence A with increasing enumeration f(n)=O(n⁵), unit difference absent from A−A, and one fixed coloring of A in three colors such that, at every ordinary prefix F_n,

    |(F_n+F_n) ∩ (1+F_n+F_n)| / n → 1/2,
    B_n(1)/(n/3)² → 3/2.

Every unit-shift pair row has four distinct vertices. Each color has n/3+o(n) vertices in the prefix. Here B_n counts ordered pairs of rainbow triple-sum sites sharing a vertex at displacement one. The coefficient 1/2 is the largest possible when only ordinary rows occur, and 3/2 is the largest possible for asymptotically balanced colors at an off-difference shift. These concern the ordinary/rainbow statistics. The different construction in [UniformQuinticShiftExtremizers.md](UniformQuinticShiftExtremizers.md) attains 2/3 for unrestricted rows with doubled summands.

## A block with the sharp finite ordinary count

For odd m≥5 take independent variables b₀,…,b_(m−1),U,C. Center indices on b are read modulo m. The 2m+1 labeled sites are C+b_i for 0≤i<m and C+x_(−1),…,C+x_(m−1), where

    x_(−1)=U−b_(m−2)−b_(m−1),
    x_i=U+i+1−b_(i−1)−b_i                   (0≤i<m).

The m prescribed records are

    x_i+b_i−x_(i−1)−b_(i−2)=1.

Here the common translation C cancels. Each record has four distinct formal labels, and each b_i appears in at most four site expressions, each involving one or two local b coordinates. The recurrence above solves the m equations successively for x_i when the centers b_i and x_(−1) are free, so it parametrizes their entire affine solution space (adding C is redundant but useful for placement).

Write B for the m-row signed incidence matrix of the displayed equations. The graph on rows is the undirected square of a cyclic m-gon: the step-one edges are the x labels, the step-two edges the b labels. Subdivide the closing step-one edge through a ground node; this gives the two boundary x labels. All edge weights are one, and each sign is the incidence sign for the orientations of steps +1 and +2. If an integral combination z of site coordinates is constant h on the affine family, row-space duality gives z=Bᵀc and h=Σc_i. Ground has potential zero, and the integral edge jumps force all c_i to be integers. The ℓ¹ norm of z is the total variation of these potentials.

Every nonempty proper subset has edge boundary at least four. Moreover if both it and its complement have at least two rows, the boundary is at least six. On the original cycle, a step-one boundary of two forces a consecutive arc; four step-two edges cross an arc when both sides have length at least two. If at least four step-one edges cross, the step-two cycle supplies at least two more, since m is odd. Singletons have four ordinary incident edges. Subdividing the closing edge through ground cannot lower the boundary of a row subset. The full set has boundary two after subdivision.

If h=0 and z≠0, the potential has positive and negative entries. Their nonempty level sets each contribute at least four to total variation, giving ||z||₁≥8. Every nontrivial equality of triple multisets would have norm at most six. Hence the formal block is B₃, including distinctness of single vertices by padding.

For a constant directed single-site difference the norm is two, so an integer coarea argument permits only h=0 or ±m, by a full constant level. For a constant pair-sum difference its norm is at most four. There can be one proper level of size 1 or m−1, or up to two full levels. Thus the possible h are contained in

    {0,±1,±(m−1),±m,±2m}.

In particular the only coefficient vectors for a positive unit difference are single positive rows: a proper level contributing +1 must be a singleton of potential +1, and there is no variation left for other levels. These are exactly the m displayed ordinary rows.

The finite maximum for ordinary rows at an off-difference shift is ⌊(n−1)/2⌋ when there is at least one row. Indeed the positive and negative signs each use two distinct vertices per row and use each ambient vertex at most once, by B₃ cancellation. If 2r=n, the positive and negative vertex sums would both equal the sum of the entire set, contradicting rt≠0. Thus n=2m+1 realizes the exact finite maximum.

## Simultaneous integer realization of all blocks

Start with one positive integer. Use the same odd subexponential sizes m_j=2⌊exp(√(s+j))⌋+1 and scanned integer windows as in [UniformQuinticShiftExtremizers.md](UniformQuinticShiftExtremizers.md). The small changes to the invariant are detailed here. Put

    E_j={±m_j},
    H_j={±1,±(m_j−1),±(m_j+1),±m_j,±2m_j}.

Before appending j, keep F−F disjoint from every future H_k and every E_k+E_l for j≤k<l, and keep 2F−2F disjoint from every future E_k. These sets omit zero. Take s large for the initial condition. For j<k, E_j and H_k are disjoint, as are E_k and H_j: the m's are odd and strictly increasing, while m_i±1 and 2m_i are even. Each E_j is disjoint from each E_k+E_l by parity. The future target counts at bounded height are again polylogarithmic because the consecutive m gaps grow.

Exactly the mixed-triple and future-exclusion case split of the referenced proof applies. The common translation enforces equal new counts in any formal equality. With one new on either side, a nonzero constant single difference would be in E_j and is excluded by the old two-sum invariant; with two new, a nonzero constant pair difference would be in H_j and is excluded by the old single-difference invariant. The future one- and two-sum tests are symbolically safe by the parity observations and the old exclusions, including E_j+E_k.

Additionally forbid every new unit pair-sum comparison except the m designated rows. Among all-new comparisons, the coarea classification proves no other one is forced. For one new site on each side the old single difference would have to be 1 or 1±m_j if the new difference is constant, and all those values are excluded. Unbalanced numbers of new sites have nonzero coefficient of C. All-old comparisons were settled earlier. This adds at most N⁴ nontrivial affine constraints, where N=|F|+2m+1.

Use W=KmN⁴ and trial windows of width 20W. A trial is rejected when more than W/10 old sites of 3F−2F lie there. Rejections through N charge at most 200N⁵ by disjointness and permanence. Accepted widths sum to O(N⁵). Within the first sparse window based at L choose U,b_i∈[0,W] and C∈[L+10W,L+11W]. Every site lies in that window. Each local variable has at most four one-fresh-site expressions, each injective and excluding at most W/10 values. Every triple test with at least two new occurrences costs O(mN⁴) per local variable, and at a common variable the cancellation of any b coordinate requires another occurrence of one of its at most four sites. The remaining future-offset and unit-row tests cost O(mN⁴) as in the general scan proof. Thus sufficiently large absolute K gives an integer realization of the entire stage. This establishes all stated invariants with total cursor O(N⁵). The generic accounting step is verified in [QuinticScanBudget.lean](QuinticScanBudget.lean).

Since all blocks are physically ordered and N_j/N_(j−1)→1, the endpoint count Σm_i=(N_j−1−j−1)/2 implies r_n(1)/n→1/2 by monotonicity. The endpoint bound on the scan cursor gives f(n)=O(n⁵) throughout. Any finite row in the infinite set occurs at some endpoint; hence every such unit row is ordinary.

## One coloring for the entire infinite set

In each block divide the indices 0,…,m−1 into three consecutive bands with sizes differing by at most one, indexed by k=0,1,2. Give x_i color k in band k and b_i color k+1 modulo three in that band. Give the boundary x_(−1) the same color as x_(m−1). If i,i−1,i−2 (cyclic indices) lie in the same band, the row's positive and negative pairs both use exactly colors k,k+1. There are at most six exceptions per block, two per band boundary. The three counts in a block differ by at most two.

Use these colorings independently and retain them permanently. At endpoints the cumulative color discrepancies and total number of failed rows are O(j)=o(N_j). The relative size of each individual block tends to zero, so at every ordinary prefix all three colors have n/3+o(n) sites and at least n/2−o(n) rows have matching pairs of distinct colors. Each such row gives a shared rainbow triple pair for each vertex of its missing color. B₃ makes the resulting triples unique, and the off-difference condition prevents sharing a second vertex. Thus B_n(1)=(n/2+o(n))(n/3+o(n)), as claimed. The upper limit for any balanced coloring follows from the signed matching bound on ordinary rows.

[verify_infinite_ordinary_shift_blocks.js](verify_infinite_ordinary_shift_blocks.js) exhausts 10,902 cyclic cuts, checks 197,106 integer triple multisets for 14 explicit block specializations, and counts unit and rainbow-compatible rows. The last example has 63 vertices, 31 ordinary unit rows and 25 compatible rows for the explicit band coloring. The infinite construction is a paper proof. It leaves the unrestricted critical cubic enumeration unresolved.
