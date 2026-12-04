# Short differences required in a parent with a low-density arc

Let \(S\subset\mathbb Z/M\) have \(b\) elements, with directed multiplicities \(m(h)=|\{(x,y)\in S^2:x-y=h\}|\). The parent may now have repeated nonzero differences. Consider a particular \(K\)-arc containing \(Y\) marks. Choose \(1\le d\le K\), put \(a=K-d+1\), and assume \(2a\le M\) and \(d<M\). Write
$$
E_a=\sum_{0<|h|_M<a}(m(h)-1)_+,\qquad |h|_M=\min(h,M-h)
$$
using representatives \(0\le h<M\).

The number \(E_a\) measures how many occurrences of short directed differences remain after retaining at most one occurrence per residue. The lower bound
$$
aE_a\ \ge\
\frac{d}{1-d/M}\left(\frac{ba}{M}-Y\right)_+^2
 -(b-1)a-a^2(1-b^2/M)
\tag{1}
$$
holds for every parent and placement. Indeed the exact central second moment of the length-\(a\) counts is
$$
(b-1)a+a^2(1-b^2/M)+
\sum_{0<|h|_M<a}(m(h)-1)(a-|h|_M).
$$
This follows by counting ordered pairs of offsets. The sum is at most \(aE_a\), and the centered subwindow estimate in [the crop bound](all-cyclic-parent-cropping.md) gives the other side of (1).

Suppose \(\sqrt b=o(r)\), \(r=o(b)\), \(M=b^2+o(rb)\), \(K=rb\), and \(Y\le (1/2+o(1))r\). Choosing \(d\) nearest to \(K/4\) gives \(a/K\to3/4\) and \(ba/M=(3/4+o(1))r\). The variance baseline divided by \(a\) is \(b-1+(a/M)(M-b^2)=o(r^2)\). Thus
$$
E_a\ge (1/48-o(1))r^2.
$$
More generally, choosing \(a/K\to u\), with fixed \(1/2<u<1\), gives coefficient \((1-u)(u-1/2)^2/u\). This is maximized at \(u=(1+\sqrt5)/4\), where the coefficient is \((5\sqrt5-11)/8\).

There is a concrete interpretation for an ordinary integer Sidon parent \(S\subset[0,M-1]\). Let \(D\) be its set of positive differences. For \(1\le h<a\), reduction modulo \(M\) gives
$$
m(h)=1_{h\in D}+1_{M-h\in D},\qquad m(-h)=m(h).
$$
The ranges \(h<a\) and \(M-h<a\) are disjoint. Therefore \(E_a/2\) is exactly the number of lengths \(h<a\) for which both \(h\) and \(M-h\) are realized by the integer ruler. In particular at least \((1/96-o(1))r^2\) distinct short lengths must have these complementary partners when \(a/K\to3/4\). Each long partner comes from a mark near each end of the integer period. More explicitly, \(M-h=x-y\) gives \(h=(M-x)+y\), with \(0\le y<h\) and \(1\le M-x\le h\).

A parent retaining \(b-(1/2+o(1))r\) or more marks in the complementary arc has the low-density window used above. The conclusion specifies a necessary property for achieving this gain by cropping a parent with cyclic collisions. It does not construct an integer ruler with that property.
