# Deleting a source while retaining its original variance

Normalize the threshold to one. Assume both parts of a finite bipartite tournament have mass at least one. Use a path cover of its alternating squares and the notation of VARIANCE_DUAL.md. Fix an A-source of mass p, outgoing B mass U, incoming B mass C=B−U and source marginal m. Define
\[
 r=(1-U)_+,\qquad d=(1-C)_+,\qquad \theta=(1-r^2-d^2)/2 .
\]
For every retained subset of A sources, the argument preceding (3) there gives coefficient one half on the residual squares of the retained A vertices, with original B rows restored by integrating their deleted outgoing weights against the density \(1-x\) on the first unit of B in the resulting B order. Deleting this source affects only the incoming B vertices, with total mass C. Their weighted contribution is at most \(p\int_0^{\min(1,C)}(1-x)\,dx=p(1-d^2)/2\), in every order. Replacing the retained A residual by the original full A residual adds exactly \(pr^2/2\) to the left. Thus the effective deletion cost is at most \(p\theta\). Since \(B\ge1\), one has \(r+d\le1\) and so \(\theta\ge0\). Retention costs at most m. Choosing the retained subset to minimize these costs in (3) allows \(\min(m,p\theta)\) for each source, independently. Interchange the two parts as usual.

In the final price bound (1), the A source penalty \(p(a-cp)_+/2\), with \(c=8-b\), can therefore be replaced by \(p\theta(a-cp)_+\). The same replacement works for any face coefficient greater than both prices, with its corresponding c. Since \(r^2+d^2\ge(2-B)_+^2/2\), a uniform factor \(1-(2-B)_+^2/2\) applies to the old A penalty. The sharper value is obtained by minimizing \((1-U)_+^2+(1-B+U)_+^2\) over subset sums of the opposite weights. Its symmetric convex dependence on U implies the vertex closest to B/2 is optimal among those sums. If a single opposite atom of mass w is at least B/2, every subset sum is either at most B−w or at least w. Thus \(r^2+d^2\ge(1-w)_+^2+(1-B+w)_+^2\).

For any proven nonnegative lower bound \(L\le m\), set \(t=p\theta\). The price loss satisfies
\[
a\min(m,t)-cpm\le t(a-cp)_+-cp(L-t)_+-(cp-a)_+\min(L,t).
\]
Indeed the deficit from \(t(a-cp)_+\) is at least the two terms on the right, by splitting m and L at t. This can exploit independently established owner marginal lower bounds. These bounds are sufficient scalar inequalities. They do not resolve arbitrary weighted support. The accompanying integer replay checks both area caps and the marginal debit on finite controls; the proof above applies to arbitrary real weights.
