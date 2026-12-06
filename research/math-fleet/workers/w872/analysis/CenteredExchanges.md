# Signed sites in an interval and exchanges toward its center

Let \(A\subseteq\{1,\ldots,N\}\) have unique unordered triple sums with repetitions allowed, and put \(m=|A|\). Define

\[
 H(m)=\sum_{k=0}^{m-1}
  \left[\binom{\lfloor k/2\rfloor}{2}+\binom{\lceil k/2\rceil}{2}\right].
\]

At least \(\binom m3+H(m+1)\) distinct points of \([1,N]\setminus A\) have the form \(w=u+v-d\), with \(d\notin\{u,v\}\) and \(u,v,d\in A\). At each of these points one of its own defining labels can be replaced by \(w\) while strictly decreasing the total distance of the set from a common center. The count applies to every integer \(B_3\) set in the interval. In particular,

\[
 m+\binom m3+H(m+1)\le N.
\]

This gives the elementary asymptotic upper bound \(m^3\le(4+o(1))N\). The sharper analytic bounds developed in the predecessor work also apply. The additional information here identifies a separate exchange at every counted site.

## Choosing sites and counting them exactly

Put \(S=N+\tfrac12\), and give label \(x\) the integer cost \(r(x)=|4x-(2N+1)|\). The center is \(S/2\). Distinct integer labels have different costs because their sum cannot equal \(S\). Introduce two colors according to which side of the center contains \(x\). For \(x<y\), \(r(y)<r(x)\) is equivalent to \(x+y<S\).

For three distinct labels \(a<b<c\), the point \(a+c-b\) lies strictly between \(a,c\). Its cost is strictly less than that of the more expensive endpoint. The upper site \(b+c-a>c\) is cheaper than some defining label precisely when \(b+c<S\), in which case it is cheaper than \(a\). It belongs to the interval since \(b+c-a<S-a\le N-\tfrac12\). The lower site \(a+b-c<a\) is cheaper than some defining label precisely when \(a+b>S\). It is then cheaper than \(c\) and strictly positive since \(a+b-c>S-c\ge\tfrac12\).

These two outer-site conditions are mutually exclusive. One holds exactly when the two most expensive labels in the triple have the same color. For example, \(b+c<S\) puts \(b\) on the left and its cost above that of \(c\) whenever \(c\) is on the right. The two most expensive labels are then both on the left. Conversely, if the two most expensive are on the left they must be \(a,b\), and \(b+c<S\) follows. The other case follows by reversing the inequalities.

Order \(A\) by decreasing cost. When the third, least expensive label has \(k\) predecessors, the extra sites correspond exactly to the monochromatic pairs in that prefix. Their number is minimized by splitting the \(k\) labels as evenly as possible. Summing over \(k=0,\ldots,m-1\) gives \(H(m)\) extra sites beyond the one inner site per triple.

There are also sites with \(u=v\). For any pair \(a<b\) on the left, \(2b-a\) is cheaper than \(a\) and belongs to the interval. For two on the right, \(2a-b\) is cheaper than \(b\) and belongs to the interval. This gives at least \(\binom{\lfloor m/2\rfloor}{2}+\binom{\lceil m/2\rceil}{2}\) more sites. Pair and triple counts together give the asserted \(H(m+1)\). For distinct labels \(a<b\) of opposite colors neither of these two reflections lowers the cost.

All sites are outside \(A\) by Sidon uniqueness. If \(u+v-d=u'+v'-d'\), equality of the two triple multisets \(\{u,v,d'\}\) and \(\{u',v',d\}\) forces \(d=d'\), then \(\{u,v\}=\{u',v'\}\). This covers repeated positive labels and proves that the counted sites are all distinct. Finally \(H(m)=\tfrac12\binom m3+O(m^2)\), as follows by summing \(k^2/4+O(k)\).

## Terminal sets and the coefficient-one problem

At fixed cardinality in \([1,N]\), choose an admissible set of minimum total cost. Every designated replacement above breaks \(B_3\). The same selection works for any interval-dependent natural-valued cost, so proving a uniform cubic upper bound just on sets admitting no cost-decreasing exchange suffices for Erdős 241. The Lean development request includes the general reduction and the three centered moves.

For an exchange with site \(w\), delete the designated label first. Every equal pair of distinct unordered triples involving \(w\) can then be reduced by canceling common terms. The sole proper signed representation of \(w\) using \(A\) contained the deleted label, so an equality \(w+x=y+z\) among the survivors cannot occur. Outside the integer midpoints and centroids of \(A\), the resulting collision consequently has one of the forms

\[
  w+x_1+x_2=y_1+y_2+y_3,\qquad
  2w+x=y_1+y_2+y_3 .
\]

With \(P_2,P_3\) the exact counts of unordered nonconstant integral midpoints and centroids, at least \(\binom m3+H(m+1)-P_2-P_3\) distinct sites require such a collision. The exceptional-site analysis in *EndpointWitnessCount.md* applies to the centered minimizer since it depends only on its residue counts and cardinality. At a regularized record with \(N\ge200K\), its ordered-triple residue estimate gives \(P_3\le(1777/4000)m^3/6+O(m^2)\). Thus at least

\[
  \left(\frac{4223}{4000}-O(1/m)\right)\binom m3
\]

distinct signed sites require the displayed three-against-three collisions. The factor exceeds one because a triple can supply both an inner and an outer site. Each condition requires a witness surviving the deletion assigned to its own site. Unrestricted four-sum energy alone supplies no control of that coverage. The coefficient-one upper bound is still open.

## Finite verification

Run the adjacent worker script with

    python3 -I turnpike/verify_centered_exchanges.py

It enumerates admissible sets of sizes three through six for \(N=18,25,36\). It checks the signed-site formula per increasing triple and per pair, injection across all sites, and the lower bound. For every minimum-cost set at each nonempty size and interval, it enumerates all triple collisions after every designated exchange and checks their reduced multiplicities outside the exceptional sites.
