# A one-for-two exchange on every prescribed quartet

Let \(l<c<v<r\) be four labels of an integer \(B_3\) set \(A\). The convention allows repeated summands in a triple. Choose the endpoint \(d\) nearer to \(c\), using either endpoint in a tie. Remove \(c\) and insert

\[
 w_1=2c-d,\qquad w_2=c+r-v.
\]

Both points lie in \([l,r]\). If \(2c\le l+r\), take \(d=l\), and otherwise take \(d=r\). The second point lies strictly between \(c\) and \(r\). Each is a proper signed sum. Sidon uniqueness excludes both from \(A\), and uniqueness of proper signed triples separates them because their positive multisets are \(\{c,c\}\) and \(\{c,r\}\).

## Why the formal exchange gains a label

Give the old labels independent basis vectors in a free abelian group and interpret the new labels by their displayed formulas. The new set has unique triple sums. To prove this, cancel common entries in a pair of equal triple sums. If the differences in multiplicities of \(w_1,w_2\) are \(n_1,n_2\), the coefficient of \(c\), which was removed, is \(2n_1+n_2\). If both differences vanish, the remaining old labels are independent. Otherwise, since \(|n_2|\le3\), exchange sides if necessary to put one copy of \(w_1\) on the left and two of \(w_2\) on the right. The other terms are old, and the equality would have the form

\[
 \sum X+2v=d+2r+\sum Y,\qquad |X|\le2,\quad |Y|\le1 .
\]

The coordinate of \(v\) is at least two on the left and at most one on the right, since \(d\in\{l,r\}\) differs from \(v\). This proves uniqueness, also in the presence of arbitrarily many additional free old labels.

The phenomenon uses the permitted repeated positive label in \(2c-d\). The generic obstruction to a one-for-two exchange using only signed sites with three distinct labels therefore does not apply.

## A short relation anchored at any four labels of an interval maximum

Suppose now that \(A\) has maximum cardinality among \(B_3\) sets in its interval. Its actual integer one-for-two exchange must fail. Any resulting triple collision is nonzero as a formal vector by the free argument. Its restriction to \(\{l,c,v,r\}\) is nonzero: if that restriction were zero, the difference on the other old labels alone would be a balanced integer identity with at most three terms on each side. The original \(B_3\) property rules this out.

Each difference of one new label and one old label has a representation of order at most two on each side. Crucially \(w_1-w_2=c+v-d-r\) also has order at most two. Pair the terms of the two colliding triples and add the three representations. They yield a balanced identity of order at most six in \(A\), still nonzero on the prescribed quartet. At most five occurrences outside the quartet are necessary. After cancellation its order is at least four. If \(t\) of the six positions used outside old labels, the ordinary expansion also bounds the order by \(9-t\).

The register of *which* exchanges fail contains information beyond mere intersection with the quartet. A witness needs to occur in the modified set with \(c\) absent. For example, a collision that uses neither new label cannot certify failure.

If the quartet is one entire side of an eight-distinct-label equality of four-term sums, the same template works in the formal group modulo that equality. The four untouched labels on the opposite side occur nowhere in the two new site definitions. A nonzero multiple of the given equality has all four of these coordinates nonzero with the same sign. A difference of two triple sums of the new labels cannot have this property. A collision in a true interval maximum therefore yields a second, independent identity of order four through six. This provides a short direct proof of the second-identity implication. The 21 four-for-five certificates in the companion work establish the additional exchange using only sites with distinct positive labels.
