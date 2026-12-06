# Four independent label orientations suffice for a two-by-two additive allocation

On the dense original nine-vertex graph, write \(N_{ij}\) for the four independent neighbors of the hub and \(P_0P_1,Q_0Q_1\) for the two matching edges. If \(P_0,P_1\) have equal capacities and \(Q_0,Q_1\) have equal capacities, then the two pair means may differ and the four \(N\) capacities are entirely unrestricted. The minimum unordered half energy is strictly below \(1/50\) at every positive weighting in this six-dimensional stratum.

The exact boundary equality sets are two squares. For the first, the hub and both \(P\)-vertices have capacity \(1/5\), the \(Q\)-vertices are absent, and each of the two \(N\) row sums is \(1/5\). For the second, exchange \(P,Q\) and use column sums. The two entries in each occupied row or column can be any nonnegative split of \(1/5\). On template 2041 these remain equality points only if the \(N\)-vertex at local index 2 has zero capacity. The two-square statement applies to the paired-capacity stratum.

## Allocation lemma

Consider an additive table of prices \(p_i+q_j\). Fix the price coordinate along which the smaller price step occurs, and call that step horizontal. This chooses names for the coordinates without interchanging the actual matching pairs. Represent the four capacities in increasing *price* order by
\[
 \begin{matrix}a&b\\c&d\end{matrix}.
\]
The four admissible operations independently flip the two horizontal labels and the two vertical labels. They do not exchange axes. Let the sorted price gaps be \(\alpha,\beta,\alpha\), with \(\alpha,\beta\ge0\). For a selected mass \(r\), the least cost in any chosen orientation is the greedy cost. Above \(r\) times the cheapest price, that cost is
\[
 \alpha[(r-a)_++(r-W+d)_+]+\beta(r-a-b)_+,\qquad W=a+b+c+d.
\]
For every \(r\in[0,W]\), at least one of the four orientations has greedy cost no greater than the equal-capacity table with entries \(W/4\).

When \(W=0\) this is immediate. Otherwise scale the capacities and \(r\) so \(W=4\). Choose the heavier row first, and initially put its larger entry \(a\) first. Then \(a\ge1,\ a+b\ge2\). Whenever \(a\ge d\), the elementary hinge comparison
\[
 (r-a)_++(r-4+d)_+=\max(0,r-a,2r-4-a+d)
 \le \max(0,r-1,2r-4)
\]
proves the desired two outer price terms, and \(a+b\ge2\) proves the middle one. If \(d>a\) but \(b\ge1\), choose \(b\) first instead. Its opposite \(c\) is no larger than \(b\), because \(b-c=(a+b)-(c+d)+d-a>0\). The same argument applies.

The only remaining capacity order has the explicit description
\[
 a=1+s+y,\quad b=1-y,\quad c=1-2s-y-e,\quad d=1+s+y+e ,
\]
where \(s\ge0,\ y,e>0,\ 2s+y+e\le1\). In particular \(a+b=2+s\), \(d\le2\). Let \(A\) denote the original orientation and \(D\) its simultaneous row and column reversal. For \(0\le r\le2\), orientation \(A\) works, since \(a\ge1,\ d\le2,\ a+b\ge2\).

For \(2\le r\le4\), subtract the equal-table hinge sums. Each entry below gives the coefficients of \(\alpha,\beta\) in the resulting cost difference.

| Orientation | \(r=2\) | \(r=3\) | \(r=4\) |
| --- | --- | --- | --- |
| \(A\), with order \(a,b,c,d\) | \((-s-y,0)\) | \((e,-s)\) | \((e,-s)\) |
| \(D\), with order \(d,c,b,a\) | \((-s-y-e,s)\) | \((-e,s)\) | \((-e,s)\) |

If \(\alpha e\le\beta s\), choose \(A\). Otherwise choose \(D\), which at \(r=2\) also has difference at most \(-\alpha(s+y)\). The chosen orientation has nonpositive cost difference at all three integer breakpoints. Its greedy cost is convex as a function of \(r\), whereas the equal-table cost is affine on each of \([2,3]\) and \([3,4]\). This proves the comparison at every intermediate real \(r\). The argument permits zero capacities and tied prices.

## Application to the original graph

For \(w\), let \(w_*\) keep the hub, replace each matching pair by its own mean, and replace all four \(N\)-capacities by their common mean. If the two pairs are already internally equal, start with any half for \(w_*\), retaining its hub amount, its four selected matching amounts, and its total on \(N\). The two pairs of selected matching amounts set the additive prices on \(N\). The four allowed flips are feasible because they only interchange equal capacities inside a pair. Apply the allocation lemma to choose an orientation and to fill the actual \(N\)-capacities greedily. This preserves the hub interaction and both matching-edge products, and weakly decreases neighbor-to-matching energy. Hence \(m(w)\le m(w_*)\).

The original 265-node certificate in `Nine-pair-mean-strictness.md` bounds \(m(w_*)\) strictly below \(1/50\) except at its balanced boundary parameters and their pair exchange. At such a parameter the nonempty support is a blow-up of the five-cycle with class capacities \(h,N_{0*},p,p,N_{1*}\), or the analogous column capacities. The known exact weighted five-cycle result gives equality exactly when all five class capacities are \(1/5\). For the thinner graph one original edge from the hub to local neighbor 2 is missing. If both of these original weights are positive, the balanced missing-edge result gives a strict inequality. If the neighbor has zero weight, the missing edge makes no contribution.

The two different rearrangement results also give a computable bound for every weighting, allowing simultaneous inequalities in both the \(N\) capacities and the matching pairs. Set
\[
 D_N=\sum_{i,j}|w_{N_{ij}}-\overline w_N|,\qquad
 D_T=|w_{P_0}-w_{P_1}|+|w_{Q_0}-w_{Q_1}|.
\]
The original unordered clip-and-fill bound gives
\[
 m(w)\ \le\ m(w_*)+\tfrac14\min(D_N,D_T).
\]
For \(D_N\) first use the half for equal \(N\) and the actual matching weights. For \(D_T\) first use the half for the actual \(N\) weights and equalized matching pairs. The published tetrahedron certificate provides a quantitative witness bound for \(m(w_*)\) on each cell. The displayed bound gives a sufficient condition for strictness beyond both exact strata.

Run `node verify_nine_four_flips.mjs`. It checks all signs needed for the exceptional hinge formulas across their complete parameter simplex, all 48 affine endpoint coefficient identities, and 1,072 actual original-graph rearrangements at rational barycentric weights from all 134 certified tetrahedra. Its only permitted label changes are independent flips of the two pairs. The independent simplex replay in `verify_nine_pair_means.mjs` covers all original donor selectors and the source-bound subdivision itself.
