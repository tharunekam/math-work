# Weighted tangent pairs at a weight-twelve pivot

For a weight-twelve short point \(z\) in the regular ternary host model, the other 111 short points satisfy
\[
                    \boxed{\displaystyle S=\sum_{y\ne z}w_y^2\le498.}
\]
The proof uses the established bounds \(w_z+w_y\le21\) on pairs of distinct shorts and \(51\) on the total short weight of a rank-five section. It applies to any such pivot.

Project from \(z\) to \(\mathrm{PG}(5,3)\). The 72 nonpivot planes each contain four marked points forming a quadrangle. A marked point of weight \(w_y\) has incidence \(3w_y\), and any unmarked point has incidence at most three. At a marked point on one of these planes, \(1\le w_y\le9\). A line shared by two planes contains exactly one marked point and three ordinary points of incidence three. In particular it is tangent to both quadrangles. [Projected incidence counts](MAXIMAL-PIVOT-PROJECTION.md)

For a plane \(P\), let \(k_P\) count planes meeting it in a line, \(d_P\) count disjoint planes, and \(W_P\) be the sum of its four marked weights. Write \(L,D\) for the numbers of unordered line-sharing and disjoint pairs, and \(\delta=288-2L\) for the total degree deficit. The local and global counts give
\[
 j_P=d_P/3=19+k_P-W_P,\quad
 \sum_P W_P=3S,\quad
 6L+4104=2D+9S,\quad
 2D+9S+3\delta=4968.
\]
Also \(S\) is even because the weights sum to \(96\) and \(w^2\equiv w\pmod 2\). [Tangent graph identities](MAXIMAL-TANGENT-GRAPH.md)

## The two endpoint bounds

Take a line-sharing pair \(P,Q\) with marked point \(y\) on their shared tangent. Their span is a projective solid \(U\) and contains at least seven different marks. Its preimage under projection is a rank-five section through \(z\), so the total weight on marks in \(U\) is at most \(51-12=39\). The 40 points of \(U\) therefore have at most \(3(40-7)+3\cdot39=216\) incidences with the 72 planes. Write \(p,l,s\) for the numbers of planes meeting \(U\) in a plane, a line, or a point. Every one meets \(U\) by the projective dimension formula. Since \(p\ge2\),
\[
 13p+4l+s\le216,\qquad p+l+s=72,\qquad s\ge24+3p\ge30.
\]

A plane meeting \(U\) in a single point can meet both \(P\) and \(Q\) only at a point on their shared tangent. At its three ordinary points at most three incidences remain in total, and at the marked point at most \(3w_y-2\) remain. Consequently \(d_P+d_Q\ge29-3w_y\). Both endpoint counts are multiples of three, giving
\[
                         d_P+d_Q+3w_y\ge30.
\]
If a third plane contains the tangent, the three ordinary points are saturated and at most \(3w_y-3\) incidences remain at the mark. In that case
\[
                         d_P+d_Q+3w_y\ge33.
\]

## Sum over tangent edges

Let \(T\) count tangents contained in three projected planes. Each such plane has just the other two as line-sharing neighbors. Indeed, a different tangent would meet the triply occupied tangent at a saturated ordinary point. The \(3T\) incident planes are thus distinct. Let \(X\) be the sum of \(d_P\) over them. Give each edge on a triply occupied tangent weight \(\alpha=1/2\), and each other edge weight \(1\).

Put \(A=2\sum_{PQ}\alpha(d_P+d_Q)\) and \(B=2\sum_{PQ}\alpha w_y\). Summing the endpoint bounds gives \(A+3B\ge60L-81T\). At a vertex the sum of incident edge weights equals its number of distinct shared tangents. This number is at most four, and equals one on a triply occupied tangent. Thus \(A\le16D-6X\).

Call a mark of a plane *private* here if its tangent in that plane is unshared. Let \(H_1\) be the total private weight on the planes outside the \(3T\) distinguished planes, and \(H_3\) the corresponding total on those \(3T\) planes. The shared mark of a simple edge occurs in two plane incidences, and the shared mark of a triple tangent in three. Hence \(B+H_1+H_3=3S\).

On a triple-tangent plane \(k_P=2\) and \(W_P=21-j_P\). Its sole shared mark has weight at most nine, so its private weight is at least \(12-j_P\). Therefore \(3H_3\ge108T-X\). On the remaining planes the number of private marks is \(\sum(4-k_P)=\delta-6T\). Each has weight at least one, so write \(H_1=\delta-6T+E\) with \(E\ge0\). Substitution into the edge sum, using \(6L+4104=2D+9S\), gives
\[
  4D+81S+5X+3\delta+9T+3E\le41040.
\]
Eliminating \(\delta\) gives
\[
        2D+72S+9T+5X+3E\le36072.                         \tag{1}
\]

## The integer-degree refinement

For a nontriple plane with degree \(k\), put \(j=d_P/3\) and let \(H\) be its private marked weight. If \(k\le2\), the \(k\) shared marks have total weight at most \(9k\), hence
\[
 H\ge19-8k-j\ge7-2k-j.
\]
If \(k\ge3\), the lower bound \(H\ge4-k\) also implies \(H\ge7-2k-j\). Subtracting \(4-k\) and summing over nontriple planes now gives
\[
                   3E\ge 3\delta-216-2D-9T+X.
\]
Here \(\sum_P(3-k_P)=\delta-72\), the triple planes contribute \(3T\) to that sum, and \(\sum_{P\text{ nontriple}}d_P=2D-X\).

Applying this lower bound in (1) gives \(72S+3\delta+6X\le36288\), or \(63S-2D+6X\le31320\) by the incidence identity. Also (1) gives \(72S+2D\le36072\). Addition gives \(135S\le67392\). Since \(S\) is even, \(S\le498\).

The stock Lean module checks the point-only count, the two endpoint estimates, both private-weight inequalities, the aggregate weighted inequality, and the final elimination from the displayed counting hypotheses. [Lean source](WeightedTangentProjection.lean) · [Kernel reimport](weighted-tangent-kernel.log)
