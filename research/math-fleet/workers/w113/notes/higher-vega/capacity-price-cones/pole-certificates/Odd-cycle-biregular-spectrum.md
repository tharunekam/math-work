# Exact sparse halves on every balanced regular odd-cycle template

Let n≥3 be odd. A finite weighted graph, or a graphon, has n independent classes of mass 1/n. Edges occur only between consecutive classes of C_n. In each consecutive bipartite block, every vertex on either side has degree p/n into its other side, almost everywhere for graphons. The common relative density p lies in [0,1]. The edge arrangement within each block is unrestricted.

The smallest possible unordered physical-half minimum β over all such graphons at density p is

| Relative density | Smallest possible β |
| --- | --- |
| 0≤p≤1/2 | 0 |
| 1/2≤p≤n/[2(n−1)] | (2p−1)/(4n) |
| n/[2(n−1)]≤p≤1 | p/(2n²) |

In the last interval every graph satisfying these degree specifications has exactly that minimum. Each rational parameter is attained by finite simple graphs with equal vertex weights. At n=5 the critical density is 5/8. The argument below establishes every index and every real density from one local inequality.

## A rectangle estimate

Use relative measure one on each class. For a physical half let s_i∈[0,1] be the selected proportion of class i, so Σs_i=n/2. For two consecutive fractions x,y put d=1−p. Their selected relative edge mass is at least

    L_p(x,y) = max{0, x(y−d), y(x−d), p(x+y−1)}.

The two middle bounds hold since the missing kernel has constant row and column degrees d and can remove at most d min(x,y) from xy. The last bound follows from nonnegativity of the complementary selected rectangle and the prescribed row and column degrees. This argument applies to arbitrary fractional selectors by taking their pointwise complements. The physical unordered energy is at least n⁻²Σ_i L_p(s_i,s_i₊₁).

Set a=2x−1, b=2y−1, t=2p−1. An exact rewriting gives

    K(a,b) = 4[L_p(x,y)−p(x+y−1)/2]
           = max{p|a+b|, t+(1−p)|a−b|+ab}.

The centering terms sum to zero on a half. Suppose p≥1/2. For a_i=2s_i−1 write h=max_i|a_i|. On each edge let B=max(|a|,|b|)≤h, C=min(|a|,|b|), and σ=sign(ab). The second entry of the maximum minus its first is exactly (1−B)(t−σC). When t−σC≥0 this is at least (1−h)(t−σC); otherwise the maximum is at least its first entry. Since 2σC=|a+b|−|a−b|,

    K(a,b) ≥ (1−h)t+[p−(1−h)/2]|a+b|+[(1−h)/2]|a−b|.

## Closing the cycle

Both absolute-value coefficients are nonnegative. On an odd cycle the alternating sum of n successive pair sums a_i+a_i₊₁ equals 2a_i. Consequently Σ|a_i+a_i₊₁|≥2h. Also Σ|a_i−a_i₊₁|≥2(max a_i−min a_i)≥2h since Σa_i=0. Adding the edge inequalities yields the quantitative bound

    4n² · energy ≥ ΣK ≥ nt(1−h)+2ph ≥ min(nt,2p).

It forces any half attaining the universal lower bound in 1/2<p<n/[2(n−1)] to bisect every class (h=0). For p>n/[2(n−1)] a minimizing half completely fills or omits at least one class (h=1). The same formula quantitatively controls h for near-minimizing halves.

## Attaining the bounds

Write n=2r+1. Fully select class 0 and the r−1 classes 3,5,…,2r−1, and select half of class 1. Only edge 0,1 contributes, giving p/(2n²) for every block arrangement. Rotation places this pair on any prescribed edge. More generally, if different consecutive blocks have biregular relative densities p_i and p_min=min p_i≥n/[2(n−1)], the exact answer is p_min/(2n²). Scale each block by p_min/p_i to get a dominated common-density kernel with that lower bound, then apply the selector on a least-density pair to realize it in the original graph.

For p≤1/2 bisect each class, connect only opposite pieces across consecutive classes at relative density 2p, and take the first piece of every class. This is an independent half. For 1/2≤p≤n/[2(n−1)] make both opposite rectangles complete and put relative density 2p−1 in each same-label rectangle. The block density is p and the first pieces have energy (2p−1)/(4n). Constant kernels realize these constructions at all real p. At rational p take equal-sized finite pieces and realize each rational-density regular rectangle as a union of cyclic perfect matchings.

In the open middle interval the construction describes every case attaining the lower envelope, with arbitrary biregular fine structure in the two same-label rectangles. Indeed every class must be bisected. On each neighboring pair equality at x=y=1/2 forces both opposite selected–unselected rectangles to be complete: the chosen first half has total degree p/2 into the other class and must send its full possible weight 1/4 into the opposite half, in both orientations. A point with a strictly fractional selector would be forced to connect to almost every point of the other class from these two rectangle conditions, contradicting p<1. Fubini gives the same assertion on graphons. Thus the selectors give genuine bisections, and row and column balance then give relative degree 2p−1 in each same-label rectangle. These conditions also suffice.

## Approximate degrees

The same bound is quantitative for arbitrary allowed edge blocks on balanced classes. Let p_i be the actual relative density of block i and p_*=min p_i. Use probability measure separately on each class and denote the row and column degree functions in that block by dᵣ,d𝚌. Put e_i=∫|dᵣ−p_i|+∫|d𝚌−p_i| and let F_n(p) be the piecewise minimum in the table. Then

    F_n(p_*)−(1/(2n²))Σe_i ≤ β ≤ p_*/(2n²).

The upper selector on a least-density pair takes the fraction 1/2 uniformly there, and uses only the total edge weight of that pair. For the lower bound each degree deviation has mean zero. Pairing it with a selector between zero and one has absolute value at most half its L¹ norm. The derivation of the four rectangle bounds therefore gives actual selected mass ≥L_{p_i}(x,y)−e_i/2: each middle bound uses one marginal, and the complementary-rectangle bound uses both. Every defining entry of L_p is nondecreasing in p when it is positive, so L_{p_i}≥L_{p_*}. Summing and applying the odd-cycle inequality proves the claim.

The separate `Balanced-pentagon-biregular-spectrum.md` and its exact stationary-point audit at p=5/8 give an independent verification for the pentagon. The proof in this note is symbolic for every odd n.
