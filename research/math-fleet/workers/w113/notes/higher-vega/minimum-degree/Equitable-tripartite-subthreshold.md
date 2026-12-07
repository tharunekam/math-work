# A uniform sparse-half gap below one third near equitable tripartite graphs

Put \(c_0=1/50-1/200000\). For each \(b<1/200000\) with \(b>0\) there exists \(\gamma(b)>0\) such that the following holds. If a triangle-free graph \(G\) of order \(n\) has minimum degree at least \((1/3-\gamma)n\), and admits a division into three classes with sizes within \(\gamma n\) of \(n/3\) and at most \(\gamma n^2\) monochromatic edges, then some \(\lfloor n/2\rfloor\) vertices span fewer than \((1/50-b)n^2\) edges.

A stronger sequential statement permits a small average degree deficit and a small triangle density. For a graphon \(W:[0,1]^2\to[0,1]\) write \(d_W(x)=\int W(x,y)\,dy\), and let
\[
 \beta(W)=\inf_{\substack{0\le f\le1\\\int f=1/2}}\frac12\int W(x,y)f(x)f(y)\,dx\,dy .
\]
Suppose \(W_n\) have partitions \(V_{n,0},V_{n,1},V_{n,2}\) such that the following quantities tend to zero:
\[
  t(K_3,W_n),\qquad \int(1/3-d_{W_n})_+,\qquad
  \sum_i \left|\mu(V_{n,i})-\frac13\right|,\qquad
  \frac12\sum_i\int_{V_{n,i}^2}W_n .
\]
Then \(\limsup_n\beta(W_n)\le c_0\). In particular, throughout a uniform neighborhood of the degree and coloring assumptions, the near-extremal alternative is excluded. The tolerance \(\gamma(b)\) is existential. The use of the one-sided degree deficit allows a vanishing exceptional mass of low-degree vertices; an average degree lower bound by itself does not provide this hypothesis.

## Retaining the colors, degrees, and half costs in a limit

Take a subsequence realizing the limsup, and apply three-colored cut compactness. Up to measure-preserving couplings the graphons converge in cut norm, and their three color sets converge in symmetric-difference measure. Equivalently one can take regularity partitions refining all three prescribed colors before the usual compactness diagonal argument. The limit \(W\) has three independent classes \(V_i\) of measure \(1/3\). Its triangle density is zero by the counting lemma. For any measurable \(S\), the cut norm controls \(\int_{S\times[0,1]}W_n\). The integrated deficit therefore gives \(\int_S d_W\ge\mu(S)/3\), proving the degree condition almost everywhere. For the half costs, layer-cake integration of \(f(x)f(y)\) gives
\[
          |\beta(W)-\beta(U)|\le \tfrac12\|W-U\|_\square
\]
on a common coupling, using the cut norm defined by pairs of measurable subsets. Selectors on an enlarged coupling can be conditionally averaged over the fibres without changing their mass or their cost for a pulled-back graphon. For finite unweighted input, moving between any two fractional vertex occupancies at fixed total gives a concave energy. An endpoint minimum therefore has at most one fractional vertex, which can be dropped to obtain a floor half. [Diao, Guillot, Khare and Rajaratnam, *Model-free consistency of graph partitioning*, Theorem 3.7](https://arxiv.org/abs/1608.03860)

## Saturation inside the equitable coloring

Increase \(W\) to the indicator of its positive support. This preserves triangle density zero since the integrand of \(t(K_3,W)\) was nonnegative. Process the three unordered pairs of different colors in sequence. In the current pair add every nonedge of codegree zero, where codegree means the measure of the common neighborhood in the current graphon. The operation creates no positive triangle density. Each triangle can use at most one edge newly added during that pass, and the integral over the third point for almost every such edge is zero. A missing cross edge left after its pass had positive codegree there and keeps it afterwards. The resulting indicator graphon \(H\) dominates \(W\), each color remains independent, and almost every missing cross edge has positive codegree. All structural assertions below are modulo null sets. In particular the argument requires neither pointwise saturation at individual null vertices nor a maximal extension allowing edges inside color classes.

Write phase indices modulo three and define the forward degree
\[
                         P(x)=\mu(N_H(x)\cap V_{i+1})\qquad(x\in V_i).
\]
For almost every edge \(x\in V_i,\ y\in V_{i+1}\), their neighborhoods in \(V_{i-1}\) are disjoint. Their sizes are at least \(1/3-P(x)\) and exactly \(P(y)\), respectively. Consequently \(P(x)\ge P(y)\). If equality holds, \(x\) has degree \(1/3\) and the two neighborhoods partition \(V_{i-1}\) almost everywhere. Conversely if \(P(x)>P(y)\), a common neighbor \(z\in V_{i-1}\) would require \(P(y)\ge P(z)\ge P(x)\). Fubini makes these inequalities simultaneous for almost every common-neighbor triple. Saturation then joins almost every such strict drop. The three pair relations between different scores are therefore completely fixed by the phase and score order.

## The score atoms are explicit finite graphs

List the at most countably many scores with positive mass in at least one phase. Fix such a score \(t\). Put \(l_i=\mu(\{x\in V_i:P(x)=t\})\) and let \(L_i\) be the mass in \(V_i\) of score strictly below \(t\). On any nonempty phase of the atom its same-score forward degree is the constant \(c_i=t-L_{i+1}\). The presence of a same-score edge from \(i\) to \(i+1\) below means that this pair has positive product measure of edges.

If one of the three phase pairs is absent, each of the two other pairs with both phases occupied is complete. A positive set of missing pairs would require positive codegree by saturation; its common-neighbor paths must be at the same score by monotonicity, and these paths require the absent pair. Hence a three-phase partial atom is exactly a complete three-vertex path blow-up. With two or one occupied phases it is a complete pair or singleton. It has an ordered singleton representation: order its phases so the two desired cross edges, where present, follow the earlier-to-later predecessor rule. This also realizes the absent pair correctly.

If all three pairs are present, all \(l_i,c_i>0\). Almost every vertex in phase \(i\) has an outgoing same-score neighborhood of mass \(c_i\). On such an edge the partition identity in its third phase gives backward same-score degree \(l_{i-1}-c_{i+1}\) for the source. Counting the preceding pair in its two directions yields
\[
                 l_{i-1}c_{i-1}=l_i(l_{i-1}-c_{i+1}).
\]
Division gives \(a_{i-1}+a_{i+1}=1\) for \(a_j=c_j/l_{j+1}\). All three ratios are \(1/2\).

To identify the graphon on the atom, fix a generic vertex of phase 0, and denote its half neighborhoods in phases 1 and 2 by \(B_+\) and \(C_+\). For almost every vertex in \(B_+\), its phase-2 neighbors are precisely the complement \(C_-\) by the partition identity. All columns in \(C_-\) already have their full backward degree \(l_1/2\) from \(B_+\). Hence the other half \(B_-\) joins exactly \(C_+\). Every generic vertex in phase 0 must receive a single one of the two complementary \(C\)-neighborhoods. Indeed it has half of phase 1 as neighbors and cannot meet both \(B_+\) and \(B_-\) in positive mass, since the required phase-2 complements would be incompatible. The backward degrees in phase 1 split phase 0 into two equal parts. These six rectangles are precisely a complete six-cycle blow-up with the two opposite sites in each phase equal in mass.

There is an additional identity specific to equitable colors. For a full atom,
\[
                     t=L_i+l_i/2\qquad(i=0,1,2).
\]
Thus the cumulative phase vectors immediately before and after the atom are \(t\mathbf 1-l/2\) and \(t\mathbf 1+l/2\).

## Finite approximation at exactly degree one third

Order the atoms and the remaining phases by increasing score. Pairs of independently sampled phase points in the remaining nonatomic score distributions have equal scores with probability zero. Parameterizing by total cumulative mass therefore gives a continuous three-phase ordered word there, including singular score distributions and gaps. Expand each partial atom into its finite ordered representation and keep the six-site decoration inside a full atom. Between different atoms and word positions, an earlier phase \(i\) sees a later phase \(i-1\). These data determine \(H\) as a graphon up to a coupling. Positive real physical weights can always be represented by intervals of independent twins.

Retain finitely many full atoms of largest masses. Each other full atom of mass \(p\) can be opened into at most seven singleton pieces preserving the degree floor and its phase totals. Here its prefix vectors are exactly the two reflected vectors around \(t\mathbf1\) displayed above. From the start bring the remaining two prefixes up to its largest coordinate by legal moves. First raise the phase whose guard benefits from that maximum, then raise the third with equal comparison entries. Perform the reverse from the end to its least coordinate. The start maximum is at most \(t\), the end minimum at least \(t\). Traverse the intervening equal diagonal by three equal increments, in the order \(i,i-1,i+1\). Since every phase has final total \(1/3\), the singleton guard is just \(C_{i+1}\ge C_{i-1}\) on the phase-\(i\) increment. Edges outside each opened atom are unaffected. The total cost of changing pairs within discarded atoms is at most \(\tfrac12\sum p^2\), which tends to zero as more full atoms are retained.

Between the finitely many retained atoms apply the exact guarded-word discretization. Include all absolute prefixes on both boundaries of each retained atom as mesh seeds, or run the finite procedure on each open interval with its fixed starting prefix. It produces finite positive steps with precisely the same phase totals, every singleton degree at least \(1/3\), and arbitrarily small discrepancy in unordered edge mass. Each retained atom has exactly the same incident masses from all other intervals as before. The approximants are finite weighted, triangle-free and equitably tripartite. [Exact guarded-word discretization](Exact-guarded-word-discretization.md) · [Full-column opening and its edge-mass bound](Uniform-subthreshold-ordered-hosts.md)

There is a second finite approximation when one uses the already proved subthreshold inverse for cyclic images. Retain whole score atoms of mass greater than \(\eta\) and split the rest in score order into finitely many bins of mass at most \(2\eta\), without cutting an atom. In a small bin place the at most three phase populations as singleton columns in any order. All interactions outside the bin are determined by phase and strict score. The resulting change has unordered mass at most \(\eta\), and every positive singleton has degree at least \(1/3-2\eta\), since no more than its original whole bin could have been lost. Keep the large partial atoms as paths and the large full atoms as six-cycles. The resulting equitable graphs map to finite ordered cyclic hosts. This alternative needs no exact guard preservation. [Uniform subthreshold inverse for cyclic images](Uniform-subthreshold-ordered-hosts.md)

## A balanced five-cycle costs exactly \(1/225\) to color equitably

Let \(u_{ic}\) be the intersection masses between the five balanced cycle classes and the three equitable colors. Set \(a_{ic}=15u_{ic}\). Row sums are three and column sums five. The unordered monochromatic edge mass is
\[
                 \frac1{225}\sum_{i=0}^4\sum_{c=0}^2 a_{ic}a_{i+1,c}.
\]
This minimum over real overlap tables has an integral minimizer. If the bipartite support between rows and columns contains a cycle, transfer equal amounts alternately along its edges. Its length is four or six because there are three color columns. For a four-cycle the two varying row directions are opposites. For a six-cycle the three row directions, after relabeling and possibly reversing signs, are \(e_1-e_2,\ e_2-e_3,\ e_3-e_1\). In both cases every pair of distinct moving directions has nonpositive dot product. Consequently the objective is concave or affine on the transfer interval. One endpoint does not raise it and removes a support edge. At a support forest, deleting leaves successively proves integrality from the integer margins. The same argument works for any simple underlying row graph and three color columns.

There are 3,391 integer overlap tables. Thirty attain the minimum value one before dividing by 225. An attaining table has successive rows \((0,0,3),(0,3,0),(2,0,1),(0,2,1),(3,0,0)\). This is the sharp separation from balanced equitable tripartiteness for the complete balanced five-cycle. The same standalone verifier exhausts the saturated tripartite graphs on two or three vertices per color: 49 and 2,856 respectively meet the degree floor. Their score tables yield 652 full six-cycle atoms and 10,020 partial atoms, checked against the physical finite edge sets. [Independent integer census and finite score-atom checker](verify_equitable_tripartite.mjs) · [Exact receipt](equitable-tripartite-replay.json)

To apply the closed inverse, suppose a finite equitable approximant of minimum weighted degree \(1/3\) had \(\beta\ge c_0\). Its original graph lies in a complete five-cycle blow-up with each class mass differing from \(1/5\) by at most \(3\eta\), where \(\eta\le1/30000\). The original missing cross-edge mass is at most
\[
          \frac{5}{200000}\frac{1/5+3/30000}{1/10-6/30000}<\frac1{19000}.
\]
Reassign mass of at most \(15\eta/2\le1/4000\) to rebalance the cycle classes. Only pairs incident to reassigned mass can change, so the original approximant now differs from a balanced complete five-cycle by less than \(1/3000\) in unordered edge mass. Yet its three equitable colors have zero monochromatic edges, while every such coloring of that balanced five-cycle has monochromatic mass at least \(1/225\). This contradiction proves that each exact approximant has \(\beta<c_0\). The limit has \(\beta(W)\le\beta(H)\le c_0\). The sequential statement and the claimed uniform finite neighborhoods follow by contradiction. [Closed weighted inverse](Closed-one-third.md)
