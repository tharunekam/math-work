# Quotient by a maximum-weight short point

Suppose a regular elementary ternary candidate has a short point \(p\) of weight 12. Let \(V=\mathbb F_3^7\), with \(p\) also denoting its one-dimensional vector subspace. The following necessary quotient data are intrinsic; they apply for every weight distribution. See the [block hypotheses](BLOCK-PACKING.md).

There are exactly 37 selected vector hosts through \(p\). Each contains three other short projective points, and none of the 111 other short points can occur twice. Consequently these hosts exhaust all other shorts. Their images form 37 pairwise disjoint projective lines in \(\operatorname{PG}(V/p)=\operatorname{PG}(5,3)\). Their union \(X\) has 148 points. Its complement \(O\) has \(364-148=216\) points. Each line of the pencil images contains three distinct projected shorts, because projecting a cap from one of its points identifies no other pair of shorts. The fourth direction on each line has no short lift.

The remaining 72 hosts avoid \(p\), and project isomorphically onto projective planes. Write \(B\) for the projections of the positive-weight shorts other than \(p\). All of their projected points are distinct. A zero-weight short has its unique host in the pencil and cannot meet an off-pencil host.

Every quotient point corresponds to exactly three projective points other than \(p\) in its projective line of lifts. For a point of \(O\) all three lifts are nonshort, each in a unique off-pencil host. For a point of \(X\) all three lifts are already in one pencil host. Only a short lift can be in any other host, and there is at most one such lift. Therefore the off-pencil projected multiplicities are exactly
\[
 d(x)=\begin{cases}
 3 & x\in O,\\
 3w_s & x=\bar s\in B,\\
 0 & x\in X\setminus B .
 \end{cases}
\]
Each of the 72 projected planes contains exactly four points of \(B\), a quadrangle, and nine of \(O\). These 72 planes are distinct: two graph maps lifting the same three-dimensional quotient subspace into \(V\) would differ by a linear map to the one-dimensional space \(p\), so their graphs would share a vector subspace of dimension at least two.

Choose a complement to \(p\) to write each off-pencil host as the graph of a scalar linear form on its quotient three-space. At each point of \(B\), all corresponding linear forms agree on the representative vector, since the common lift is the unique short there. At each point of \(O\), the three forms take the three distinct field values, hence sum to zero. Any two projected planes sharing a projective line have graph difference with a one-dimensional kernel there; equality on the whole line would violate the host intersection bound. Its kernel is a point of \(B\). Conversely the line cannot contain two points of \(B\), since their two lifts would be shared. Thus a common projected line must be tangent to the short quadrangle of each plane at the same point.

For a quotient hyperplane \(J\), let \(a\) count the selected pencil image lines contained in \(J\), \(b\) count the projected off-pencil planes in \(J\), and let \(W_J=\sum_{\bar s\in B\cap J}w_s\). The image lines meet \(J\) in \(37+3a\) distinct points, so \(|O\cap J|=121-(37+3a)=84-3a\). The 72 projected planes each meet \(J\) in four or thirteen points. Comparing their total multiplicity gives
\[
 288+9b=3(84-3a)+3W_J,\qquad W_J=12+3a+3b .
\]

If the second moment attains its [absolute maximum 432](EXTREMAL-PACKING.md), \(B\) has exactly 32 points, each of weight three. Thus every quotient hyperplane satisfies \(|B\cap J|=4+a+b\). Every off-pencil plane then has four \(B\)-points of multiplicity nine, and nine \(O\)-points of multiplicity three. A fixed projected plane sees \(4\cdot8+9\cdot2=50\) intersections counted with multiplicity across the other 71. If \(j\) others meet it in a line, then \(50-4j\) others meet it in just a point, while \(21+3j\) are disjoint. Each of the \(j\) common tangents contributes three \(O\)-point incidences and there are only 18 such incidences, so \(j\le6\).

For a concrete signed specimen the maximum-weight pivot must share a viable signed vector-host pattern with every other short point. A necessary point-cover test restricts the allowed short set to its resulting cohost neighborhood, rejects host patterns containing any short outside that neighborhood, and checks that every projective point still has a host. This test is conditional on the pivot and is independent of the unknown off-pencil lift values.
