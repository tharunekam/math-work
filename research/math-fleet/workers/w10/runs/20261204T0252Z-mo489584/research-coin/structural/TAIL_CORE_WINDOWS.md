# Records around an arbitrary pure optimal multiset

Use the nonbinary first-departure notation from the w05 checkpoint. The denominations include \(1,2,\ldots,2^k=B\) (powers of two), the global rank is bounded by \(k\), and \(H\) is its eventual limsup. The optimum \(R(x)\) is a multiset and \(f(x)=|R(x)|\). Call a multiset pure here if none of \(1,2,\ldots,2^{k-1}\) (powers of two) occurs. The proof needs recurrence of \(H\) at arbitrarily large arguments but does not require period one.

**Window theorem.** For sufficiently large \(x\) with \(R(x)\) pure and \(q=f(x)\), the first \(N\ge x\) of rank \(H\) is exactly \(x+2^{H-q}-1\). At every integer offset \(0\le v<2^{H-q}\),
\[
                   R(x+v)=R(x)\uplus\operatorname{binary}(v).
\]
The published checkpoint's record argument proves this for a single denomination (\(q=1\)). The following deletion argument extends that conclusion to all pure optima.

Take \(x>B\) far enough that all subsequent ranks are at most \(H\). If \(q=H\), the formula is immediate. Otherwise \(N=x+t\) is a strict record relative to the origin \(x\), with \(t>0\). For each power \(2^i\le t\) with \(i<k\), one has \(f(N-2^i)<H\). Appending that coin makes an optimum of \(N\), so uniqueness puts every such coin into \(R(N)\). If \(t\ge B/2\), then \(R(N)\) contains all \(k\) distinct low powers. Since \(H\le k\), it would have sum exactly \(B-1<N\). Consequently \(t<B/2\).

Let \(j=1+\lfloor\log_2t\rfloor\). Remove the forced submultiset \(1,2,\ldots,2^{j-1}\) from \(R(N)\), and call the remainder \(W\). Let \(y=N-(2^j-1)\). For every \(0\le u<2^j\), \(W\uplus\operatorname{binary}(u)\) is a submultiset of an optimum, hence is the unique optimum at \(y+u\). Because \(t\le2^j-1\), we have \(y\le x\le N\). If \(y<x\), this explicit formula puts a low binary coin into \(R(x)\), contradicting purity. Thus \(y=x\), \(W=R(x)\), \(j=H-q\), and the entire asserted window follows.

## What a failed induction must look like

Suppose \(c,2c\in S\), in the period-one branch, and use the already established uniform rank-two extension. For any sufficiently large pure-tail optimum \(R(n)\) of size \(q\ge2\) whose smallest constituent exceeds the rank-two threshold, if \(f(n+c)\le q\) then
\[
     |R(n)\cap R(n+c)|\le q-3 .
\]
For \(q=2\) the failure is impossible. For \(q\ge3\) the intersection counts multiplicities. If it contained a submultiset \(U\) of size \(q-2\), deleting \(U\) from the two optima would give a rank-two optimum with both constituents above the threshold and a representation of its \(c\)-translate of size at most two. This contradicts the rank-two extension. At rank three a failure must have completely disjoint optima. In the same way uniform extension at rank \(p\) would force at most \(q-p-1\) common terms at the first failure above \(p\).

There is another disjointness result at the eventual maximum. If \(d\) admits localization at rank \(H-1\), then for every sufficiently large \(n\) with \(f(n)=f(n+d)=H\) and \(\operatorname{dist}(n,A_{H-1})>R(H-1,d)\), the optima \(R(n),R(n+d)\) are disjoint. A common coin \(s\) would give rank-\((H-1)\) totals \(n-s,n+d-s\). Localization finds \(w\in A_{H-2}\) within the specified radius of \(n-s\), so \(w+s\in A_{H-1}\) lies that close to \(n\). In period one, the starts violating the disjointness conclusion form an upper-Banach-zero subset among pairs of rank-\(H\) endpoints, since every fixed-radius neighborhood of \(A_{H-1}\) has upper Banach density zero.

These arguments leave the disjoint-optimizer case open. The window stops at the first maximum, and propagation past that point would require an additional argument. None of the statements rules out a bounded-rank system.
