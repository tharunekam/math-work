# Small Hall witnesses in an odd number of blocks

Let \(q=2k+1\) with \(k\ge1\). Consider any \(qn\) consecutive integers and \(s\) distinct positive divisors of size at most \(n\). If the union of their multiples in the window has fewer than \(s\) members, then

\[
 s\ \ge\ 4k^2+5k+2-\lfloor\sqrt{k}\rfloor .
\]

For three, five and seven blocks, the minimum sizes permitted by this inequality are 10, 27 and 52. The previously registered Lean reduction `Erdos711.erdos_711.parts.i.R2.H2.R1.H2.R1.H2.R1` establishes the two-block product estimate and the cutoff \(k(4k+1)\) for protected family sizes, taking \(k=\lfloor q/2\rfloor\). This result uses every block when \(q\) is odd. The numerical threshold below is best possible for the adjacent product inequalities alone. It does not assert that an actual family of divisors realizes it.

Partition the window into \(q\) consecutive blocks of \(n\) integers and denote the neighbor counts by \(x_1,\ldots,x_q\). Every divisor has a multiple in every block. For each boundary, pair the last multiple to its left in the adjoining left block with the first multiple to its right in the adjoining right block. Those two integers are consecutive multiples of the divisor. Their difference recovers the divisor and makes the map to pairs injective. Thus \(x_i x_{i+1}\ge s\) at every boundary.

Write the odd-block counts as \(u_0,\ldots,u_k\) and the intervening even-block counts as \(v_1,\ldots,v_k\). For each \(j=1,\ldots,k\), put weight \(k+1-j\) on the pair \((u_{j-1},v_j)\) and weight \(j\) on \((u_j,v_j)\). Every odd block has total weight \(k\), and every even block has total weight \(k+1\). The average of \((k+1)u+kv\) over all pairs with these weights is exactly \(T=\sum_i x_i\). In particular, some adjoining pair \(u,v\) has \((k+1)u+kv\le T\).

Under Hall deficiency we have \(uv\ge s\ge T+1\). Write \(a=u-k\), \(b=v-(k+1)\). The inequality \(uv>(k+1)u+kv\) forces \(a,b>0\) and then \(ab\ge k(k+1)+1\). We obtain

\[
 s\ge (k+1)u+kv+1=2k(k+1)+1+k(a+b)+a.
\]

Since \(a,b\) are integers, \(a+b\le2k+1\) would imply \(ab\le k(k+1)\). If \(a+b=2k+2\), then \((a-k-1)^2\le k\), so \(a\ge k+1-\lfloor\sqrt{k}\rfloor\). When \(a+b\ge2k+3\), the expression \(k(a+b)+a\) is at least \(2k^2+3k+1\). The smaller lower bound in the first case gives the claimed cutoff.

For numerical sharpness take \(h=\lfloor\sqrt{k}\rfloor\), \(a=k+1-h\), \(b=k+1+h\), and alternate block counts \(u=k+a\), \(v=k+1+b\). With \(s=T+1\), every adjacent product is at least \(s\) because \(ab-k(k+1)=k+1-h^2\ge1\). This attains equality in the cutoff formula in the integer relaxation. Sufficiency for a divisor family would require additional compatibility of its actual hit positions.

For an even number \(q=2k\), the same calculation on \(k\) disjoint block pairs gives the familiar \(s\ge4k^2+k+1\), since the minimum of \(a+b\) with \(ab>k^2\) is \(2k+1\).

## Saturated adjacent pairs and the three-block refinement

When \(k\) is a positive square, the adjacent-block arithmetic equality case itself cannot occur for divisibility. Indeed an obstruction at the cutoff would have \(T=s-1\) and every adjoining weighted cost \((k+1)u+kv=T\). Any smaller cost is ruled out by the integer optimization already proved; a larger cost contradicts the weighted average. Hence the same \(u\) occurs in every odd block, the same \(v\) in every even block, and these are the unique optimizing values found above. The proof of uniqueness uses that a larger value of \(a+b\), or a larger value of \(a\) at the minimizing sum, strictly increases the objective. For square \(k=h^2\) the formula gives \(uv=s\). Every adjacent pair map is therefore surjective.

Take three successive blocks odd, even, odd and let their neighbor sets be \(X,Y,Z\). Here \(|X|=|Z|=u\), \(|Y|=v\ge2\). For each divisor take its first and last hits in \(Y\). By saturation at the first and second boundary, each \(y\in Y\) occurs exactly \(u\) times on each of these two lists. The final middle hit is at least the first one in every row. The two lists have the same sum, so these two hits coincide in each row. Thus whenever an \(x\in X\) is paired with a \(y\in Y\) at the first boundary, the adjoining next hit in the right block is \(2y-x\). Saturation yields \(2Y-X\subseteq Z\). The sum of two finite sets of integers of cardinalities \(u,v\) has at least \(u+v-1\) elements: increasing one summand along its full set, followed by increasing the other, gives that many increasing distinct sums. This contradicts \(|Z|=u\). In particular, the numerical bound 10 for three blocks improves to 11.

In fact for three length-\(n\) blocks every family of at most **eleven** divisors satisfies Hall's neighbor-count inequality. Suppose an eleven-row counterexample exists. The adjacent product bounds and total neighbor count at most ten leave precisely two count triples, \((2,6,2)\) and \((3,4,3)\). To check this, if the middle count is \(v\), each side contains at least \(\lceil 11/v\rceil\) points and \(v+2\lceil 11/v\rceil\le10\), forcing \(v=4,6\) and equality on each side. At each boundary there are 11 chosen pairs out of 12 available. For middle points \(Y\), the first-hit and last-hit lists both equal a full list (each point repeated \(|X|=|Z|\) times) with just one entry missing from each.

At any cut between consecutive middle points the number of rows moving across the cut equals the number of first middle hits to its left minus the number of last middle hits to its left. This difference is at most one. Every row having distinct first and last middle hits crosses some cut. There are at most \(|Y|-1\) such rows. Every remaining row is centered, so its two outer hits satisfy \(z-x=2d\) and \(x+z=2y\). Distinct centered divisors use distinct endpoint pairs and distinct differences.

For \((2,6,2)\), at most five moving rows and four centered rows fit, contradicting the required eleven. For \((3,4,3)\), at least eight rows are centered. At least eight of the nine possible pairs in \(X\times Z\) thus have sums in \(2Y\); at most one endpoint pair can contribute another sum, so \(|X+Z|\le5\). The increasing-path lower bound gives equality. In the equality case \(X\) and \(Z\) are three-term arithmetic progressions with the same step. For completeness, compare two increasing lattice paths of index pairs through the \(3\times3\) sum table from \((1,1)\) to \((3,3)\), differing only in the order of their two moves across one elementary square. Both paths enumerate all five sums in sorted order, so the cross-corner sums in that square are equal. This holds at every elementary square, forcing all successive increments of either set to coincide. Then \(|Z-X|=5\), contradicting the existence of eight distinct centered differences. This excludes both eleven-row possibilities, giving twelve as a lower bound on the size of a Hall obstruction in three blocks.

## Quantitative three-block restriction for equal outer counts

More generally consider the neighbor counts \((u,v,u)\) with \(v\ge1\) and \(s\) divisors. Write \(r=uv-s\), the number of missing pairs at each cut. Each of the first-middle and last-middle lists consists of the list of every middle point repeated \(u\) times with precisely \(r\) entries removed. Across any cut between two middle points the first prefix count exceeds the last prefix count by at most \(r\). Every row with multiple middle hits therefore belongs to a collection of at most \(r(v-1)\) rows. Every row with a single middle hit gives a different pair of outer endpoints, so there are at most \(u^2\) such rows. This proves

\[
  s\le u^2+(uv-s)(v-1),\qquad s\le uv-u+\lfloor u^2/v\rfloor.
\]

This excludes equality at the preceding integer-relaxation cutoff even when some pairs are missing. Let \(h=\lfloor\sqrt k\rfloor\), \(r=k-h^2\). At the unique hypothetical minimizing counts \(u=2k+1-h\), \(v=2k+2+h\) we have \(s=uv-r\). The necessary inequality becomes \(u(v-u)\le rv\). For fixed \(h\), put \(d=v-u=2h+1\). Then

\[
 u(v-u)-rv=(2h^2+2r+1-h)(d-r)-rd.
\]

This is a concave quadratic in \(r\). It is positive at \(r=0\), and at \(r=2h-1\) its value is \(6h-1>0\). Hence it is positive throughout \(0\le r\le2h-1\), excluding the extremal obstruction for every such \(k\). The only remaining candidates for equality have \(r=2h\), or \(k+1=(h+1)^2\). The first of these, \(k=3\), is excluded as well: the forced counts are \((6,9,6)\), \(s=52\), and at most \(2(9-1)=16\) rows move, so all 36 outer endpoint pairs must be used by stationary rows. Those 36 sums lie in twice a nine-point middle set, but two six-point outer sets have at least eleven distinct sums. In all the excluded cases the bound on obstruction size increases by one. The three-block result above gives a further improvement for \(k=1\).
