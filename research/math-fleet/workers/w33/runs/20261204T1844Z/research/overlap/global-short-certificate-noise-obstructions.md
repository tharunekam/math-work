# Two obstructions to inferring a short directional certificate

A certificate fixes some of the coordinates other than \(i\) and makes
all direction-\(i\) edges on the resulting face either present or absent.
If every \(L\)-dimensional face has both edge states in each free
direction, a certificate must fix more than \(n-L\) coordinates. This
also holds for higher-dimensional faces by partitioning them into
\(L\)-faces with \(i\) free.

## Sparse permanent holes near a true extremizer

Fix any square-free \(H\subseteq Q_n\). For all sufficiently large \(n\),
there is an inclusion-maximal square-free graph \(G\) with both states in
every free direction on every face of dimension
\(L=\lceil9\log_2 n\rceil\). Its total density and each directional
density are at least those of \(H\) minus \(16n^{-5}\). On every face
of dimension at least \(L\), the corresponding total and free-direction
densities are at least the originals minus \(16n^{-3}\).

Mark vertices independently with probability \(p=n^{-5}\). A mark is
usable if no other mark lies within Hamming distance four. Independently
choose a uniform direction \(i\) and fair bit at each mark. Its square is
rooted there and uses \(i\) and its cyclic successor \(j\ne i\). Keep
three of the square's four edges. The bit chooses which of the two
parallel \(i\)-edges to omit. In particular, the \(i\)-edge incident to
the mark is either permanently blocked by a three-edge path or retained,
as prescribed by the bit. The squares of usable marks are vertex-disjoint.

For a fixed \(L\)-face and free direction \(i\), greedily pack at least
\(2^L/\sum_{h=0}^8\binom Lh\) possible centers at pairwise distance nine
or greater. Their radius-four marking events are independent. At each
center the probability of a usable mark with prescribed \(i\) and bit
is at least \(p/(4n)\) for large \(n\), because a radius-four ball has
\(O(n^4)\) vertices. The failure probability for each desired state is
at most
\[
 \exp\!\left(-\frac{p2^L}{4n\sum_{h=0}^8\binom Lh}\right).
\]
The negative exponent grows faster than \(n\), so a union bound over
at most \(2n3^n\) tests gives both edge states everywhere with probability
tending to one.

With probability tending to one the total number of marks is at most
\(2p2^n\). For a fixed face \(T\) of dimension \(m\ge L\), at most
\(n^2 2^m\) vertices lie within distance two of \(T\). The count of
marks there has mean at most \(2^m/n^3\). A binomial exponential tail
bounds the probability of exceeding \(2\cdot2^m/n^3\) by
\(\exp[-(2\log2-1)2^m/n^3]\). This holds simultaneously on every such
face by a union bound over \(3^n\) possibilities, as \(2^L\ge n^9\).

Choose a realization satisfying all these conditions. Delete all original
edges incident to the vertices \(X\) of the usable squares and insert the
prescribed three-edge paths. The result is a disjoint union of the
unmodified exterior and the paths, hence square-free. We have
\(|X|\le8p2^n\) and \(|X\cap T|\le8|T|/n^3\) on the tested faces.
Changing edges incident to \(X\) changes the normalized total or
directional density on \(T\) by at most \(2|X\cap T|/|T|\).
Greedy square-free completion can only increase these densities. Every
protected hole and every specified retained edge persists.

In particular this works starting from an exact global maximum, including
any hypothetical sequence with a fixed positive density excess and
uniformly positive direction biases. If the original restriction to
each codimension-\(o(n)\) face has density tending uniformly to the
extremal limit, the same holds after completion, because the new
restrictions are still bounded above by the extremal density in their
dimension. The construction need not be exactly edge-optimal. It
guarantees one hole per test and allows almost-full directional fibers.

## Constant conditional fractions in a coordinate-balanced family

In dimensions \(n=4^r\), take a fully frustrated signing attaining the
positive spectral bound. Each face has negative sign product and the
signed degree at every vertex is \(\sqrt n\). If \(D_i\) is the signed
flip and \(S=\sum_i D_i\), then \(SD_i+D_iS=2I\). Taking its constant
vector matrix element gives \(\mathbb E\sigma_i=1/\sqrt n\) for every
direction. Existence in these dimensions is detailed in Lujia Wang,
*The frustration index of fully frustrated hypercubes*, Proposition 5.4,
[arXiv:2611.14906](https://arxiv.org/abs/2611.14906).

Independently assign each vertex gauge value \(-1\) with fixed probability
\(\varepsilon\in(0,1/2)\), and \(+1\) otherwise. Multiply each edge sign
by the two endpoint gauges. Odd face products persist, so positive edges
are square-free. The new expected bias of every direction is
\((1-2\varepsilon)^2/\sqrt n\). Distinct edges in any one direction have
disjoint endpoints, so Hoeffding's inequality followed by a union bound
over all \(n\) directions gives, with probability tending to one, every
directional bias within half that expected value of its mean.

Let \(L=\lceil \log_2(C_\varepsilon n)\rceil<n\) for a sufficiently large
constant \(C_\varepsilon\). For each \(L\)-face and free \(i\), choose
one \(j\) outside the face. The \(ij\)-squares through its \(2^{L-1}\)
direction-\(i\) edges have disjoint vertex sets. On each square the
gauge action is transitive on the eight edge-sign patterns with the
given face product. Each target pattern has two preimages among the
sixteen vertex-gauge assignments, each of probability at least
\(\varepsilon^4\). In particular, the pattern making the tested edge the
sole omission has probability at least \(2\varepsilon^4\). A different
target pattern with a positive tested edge has the same lower bound.
Independence across the squares gives a failure probability at most
\(2\exp(-2\varepsilon^4\,2^{L-1}/8)\) for either count to fall below
\(\varepsilon^4\,2^{L-1}\). For instance \(C_\varepsilon=32/\varepsilon^4\)
makes the union bound over \(n3^n\) tests tend to zero.

Thus before and after any greedy square-free completion, *every* tested
direction on *every* face of dimension at least \(L\) has both a retained
fraction and a permanently omitted fraction of at least
\(\varepsilon^4\). The initial coordinate biases are uniformly of order
\(n^{-1/2}\), and completion preserves their positive lower bounds.
The initial density excess vanishes. This example supplies constant
conditional missing fractions but does not realize a fixed excess or
establish exact global optimality.
