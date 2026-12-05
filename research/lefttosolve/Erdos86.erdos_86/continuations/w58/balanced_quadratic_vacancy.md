# Asymptotically optimal sequences can have a positive density of empty squares

Let \(p_n\) be the unrestricted maximum edge density of a square-free
subgraph of \(Q_n\). There is a sequence of square-free graphs of
densities \(p_n-o(1)\) whose empty-square proportions stay bounded
away from zero. The sequence can be chosen edge-maximal in each
dimension. The assertion concerns existence of an obstructing sequence.
It leaves open the cofinal requirement that there also exist
asymptotically optimal graphs with sparse empty squares.

## A balanced construction

Partition the axes into \(X,Y\) of sizes \(a,b\ge2\). In direction
\(i\in X\), retain the edge when the weight on \(X\setminus\{i\}\)
is even. In direction \(j\in Y\), retain it when the parity of
\(Y\setminus\{j\}\) equals \(q(|x_X|)\), where the successive values
of \(q\), modulo four in its argument, are \(0,1,1,0\).
Over \(\mathbb F_2\),
\[
 q(|x_X|)=\sum_{k\in X} x_k+\sum_{\{k,l\}\subseteq X}x_kx_l .
\]
The equality follows by evaluating
\(|x_X|+\binom{|x_X|}{2}\bmod2\).
The directional indicators have degree at most two and omit their
own coordinate. Every row has density exactly one half, since it
tests a parity on at least one free same-block coordinate.

On a same-block face, each of the two directions has one retained
parallel side, so the face has exactly two edges. For a cross face
let \(u\) be the outside \(X\)-weight. If \(u\) is even, the two
\(X\)-edges are both present and \(q(u)\ne q(u+1)\), giving exactly
one \(Y\)-edge. If \(u\) is odd, both \(X\)-edges are absent and
\(q(u)=q(u+1)\). The outside \(Y\)-parity makes the two \(Y\)-edges
simultaneously present or simultaneously absent with equal probability.
The outside \(X\)-parity is also fair. Hence every cross face is
square-free and its vacancy probability is \(1/4\).
The **overall vacancy proportion** is
\[
 v_{a,b}=\frac{ab}{4\binom{a+b}{2}},
\]
which tends to \(1/8\) for equally sized blocks.

## Consequences for near-optimality and repair

The sequence \(p_n\) decreases by averaging restrictions to coordinate
facets, and \(p_*=\lim p_n\ge1/2\) by the construction. If
\(p_*=1/2\), the graphs just constructed have densities \(p_n-o(1)\).
They may be saturated by adding edges while preserving square-freeness.
The total density of additions is at most \(p_n-1/2=o(1)\).
An edge belongs to \(n-1\) squares and there are four incidences per
geometric square. Thus a set of additions of edge density \(\delta\)
changes the vacancy proportion by at most \(4\delta\). The saturated
graphs still have limiting vacancy \(1/8\).

If \(p_*>1/2\), take true extremizers. With geometric vacancy \(v\)
and edge density \(p\), the established empty-square inequality gives
\[
 v\ge\frac{4n(p-1/2)^2-1}{n-1}.
\]
This is the rooted inequality of the W58 *EmptySquare.lean* bridge
divided by \(2^n n(n-1)\), the number of rooted ordered squares.
Consequently the extremizers have lower limiting vacancy at least
\((2p_*-1)^2>0\). This proves the assertion in both cases.

More generally, transforming the explicit graphs into any graphs of
vacancy \(o(1)\) requires additions of relative density at least
\(1/32-o(1)\). If the final edge density tends to one half, it
requires deletions of relative density at least \(1/32-o(1)\) as
well. Their normalized edge symmetric difference is therefore at
least \(1/16-o(1)\). The inputs already have the same density in
every direction and their row indicators have algebraic degree at
most two.

Run *balanced_quadratic_vacancy.py* to enumerate every edge and face
of the indicated finite examples and recover the directional
multilinear degrees from their truth tables.
