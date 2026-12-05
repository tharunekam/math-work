# Directional rows depending on Hamming distance

Let \(f_i(x)\) indicate the edge from \(x\) in direction \(i\) in a
square-free subgraph of \(Q_n\). A radial row has the form
\[
 f_i(x)=g_i(h_i(x)),\qquad
 h_i(x)=d(x_{-i},c_{i,-i}),
\]
where \(d\) is Hamming distance, \(c_i\) is a binary center, and
\(g_i:\{0,\ldots,n-1\}\to\{0,1\}\) is arbitrary. Both the center
and the weight profile may depend on the direction. The value of
\(c_i\) at coordinate \(i\) is immaterial.

**Theorem.** If all rows are radial, their overall edge density is
at most \(1/2+O(\sqrt{(1+\log n)/n})\). If the rows in a
sequence of square-free graphs admit radial approximations whose
mean disagreement, averaged over rows and vertices, tends to zero,
their limiting upper density is still at most one half.

## Locating a square from two row centers

Write \(m=n-2\), assume \(m\ge1\), and put
\(b_m=2^{-m}\binom m{\lfloor m/2\rfloor}\).
On a uniformly sampled face in directions \(i,j\), the parallel
\(i\)-edges are both present exactly when the \(m\) outside bits have
distance \(h\) from the restricted \(i\)-center for which
\(g_i(h)=g_i(h+1)=1\). The orientation of the center in direction \(j\)
merely swaps the roles of the two edges. Call such an \(h\) active.

If \(p_i=\mathbb E f_i>1/2+\varepsilon\) and
\(\varepsilon\ge2b_m\), there is an active \(h\) of **each prescribed
parity** within \(s=\sqrt{(m/2)\log(8/\varepsilon)}\) of \(m/2\).
Indeed, let \(Y\) be binomial with \(m\) independent fair bits,
and \(w_h=\mathbb P(Y=h)\), extended by zero. The expectation of
\(g_i(Y)+g_i(Y+1)\) is \(2p_i\). Conditioning \(Y\) on either parity
changes it by at most
\[
 \sum_h |w_h-w_{h-1}|=2b_m.
\]
To see the bound, subtract the unconditional sum from the
parity-conditioned sum, and shift the index in the term \(g_i(h+1)\);
the coefficient of each \(g_i(h)\) is \(\pm(w_h-w_{h-1})\).
Hence the probability of an active weight conditionally on either
parity is at least \(2p_i-1-2b_m\ge\varepsilon\). The binomial tail
bound \(2\exp(-2s^2/m)\) for \(|Y-m/2|>s\) is at most
\(\varepsilon/4\); conditioning on parity costs a factor of two.
In particular central active weights have conditional mass at least
\(\varepsilon/2\) on each parity.

Suppose two restricted centers have distance \(r\). A specified pair
of weights \(h,k\) occurs for exactly
\[
 \binom{m-r}{(h+k-r)/2}\binom r{(h-k+r)/2}
\]
outside assignments, interpreting invalid or nonintegral entries as
zero. The binomial factors count mismatches on coincident and differing
center bits. If \(r,m-r\ge2s\), any two central weights with
\(h+k\equiv r\pmod2\) give a positive count. Taking active weights of
compatible parities then gives a fully present square. Thus for any
two high rows \(\min(r,m-r)<2s\).

## Counting high rows

Choose one high center \(c\). In any other high row one may complement
the entire center and replace \(g_i(h)\) by \(g_i(n-1-h)\) without
changing the edges. Choose the orientation so that every high center
disagrees with \(c\) in at most \(D=2s+2\) positions, including the two axes
which were omitted in the pairwise comparison.

For a vertex \(x\) let \(S(x)\) be the high axes satisfying
\[
             x_i=c_i^{\,\mathrm{ref}},\qquad
             g_i(h_i(x))=g_i(h_i(x)+1)=1 ,
\]
where \(c_i^{\,\mathrm{ref}}\) is bit \(i\) of the common reference
\(c\), and \(g_i(n)=0\). For \(i,j\in S(x)\), if row \(i\)'s
center agrees with \(c\) at \(j\), then flipping \(j\) increases
\(h_i(x)\) by one. If agreement also holds in the reverse direction,
the four face edges are present. Every unordered pair in \(S(x)\)
must therefore consume a distinct directed center disagreement.
This gives \(\binom{|S(x)|}{2}\le D|S(x)|\), hence
\(|S(x)|\le 2D+1\).

Let \(A_i\) be the active weights and take \(B\) to be a fair bit
independent of \(Y\). The distance \(h_i(x)\) has the law of \(Y+B\)
and is independent of \(x_i\). Since
\(\mathbb E[g_i(Y)+g_i(Y+1)]=2p_i\), we obtain
\[
 \Pr(i\in S)=\tfrac12\Pr(Y+B\in A_i)
 \ge\tfrac14\Pr(Y\in A_i)\ge\tfrac14(2p_i-1)_+ .
\]
The first inequality retains the event \(B=0\). Taking expectations
in the pointwise bound on \(|S|\) shows that the sum of the positive
excesses \((p_i-1/2)_+\) over all high directions is at most
\(4D+2\). Choose \(\varepsilon=2b_{n-2}\) for all sufficiently
large \(n\). The usual central binomial coefficient estimate gives
\(b_{n-2}\asymp n^{-1/2}\), so \(D=O(\sqrt{n(1+\log n)})\).
Each other row contributes at most \(\varepsilon\) positive
excess. Consequently the overall density is at most
\(1/2+\varepsilon+(4D+2)/n\), as claimed.

When all the rows in a group share a common center up to complement,
orient their profiles to that center. For every outside weight
\(0\le h\le n-2\), at most one profile in the group can be active.
Indeed, a pair of active profiles in directions \(i,j\) would give a
square on any outside assignment at distance \(h\) from that center.
Sum \(g_i(h)+g_i(h+1)-1\) over the directions of density greater
than one half in the group. Only active profiles contribute
positively, so the sum is at most one. Averaging over \(Y\) gives
\(\sum_i(2p_i-1)_+\le1\) within the group. Thus \(M\) projective
centers give overall density at most \(1/2+M/(2n)\) for \(n\ge2\).
The single-center bound is attained by taking one full row and each
other row to be the even-weight profile at the same center.

## Stability under approximate radial dependence

Fix an excess \(\varepsilon>0\), and discard \(o(n)\) rows so that
each remaining row has a radial approximation with disagreement
probability at most \(\tau_n\to0\). Markov's inequality permits this
under the mean-disagreement hypothesis. In an actual high row the
radial approximant has density \(>1/2+\varepsilon/2\) for all large
\(n\). Fix \(0<\gamma<1/2\).

Two such approximants cannot have restricted center distance
\(\gamma m\le r\le(1-\gamma)m\) for all sufficiently large \(n\).
Indeed on each parity the central active weights of either row have
mass bounded below in terms of \(\varepsilon\), hence there are at
least \(c_\varepsilon\sqrt m\) distinct such weights, since each
has probability at most \(b_m=O(1/\sqrt m)\). Take compatible
parities. Each of the resulting weight pairs has probability at least
\(c_{\varepsilon,\gamma}/m\). To verify this last statement, divide
the joint-count formula by \(2^m\). The two binomial variables have
lengths at least \(\gamma m\), and their arguments are within
\(O_\varepsilon(\sqrt m)\) of their respective means. A fair binomial
of length \(l\) assigns probability at least \(c_K/\sqrt l\) at each
integer within \(K\sqrt l\) of its mean: the central probability has
this order by unimodality and Chebyshev's inequality, and the product
of the consecutive binomial-coefficient ratios out to \(K\sqrt l\)
is bounded below by a positive constant depending on \(K\).

The two radial rows would consequently produce a full square with
probability bounded below independently of \(n\). Under uniform
sampling of a rooted face, failure of at least one of the four
approximations has probability at most \(4\tau_n\). This contradicts
square-freeness. Orient all high radial centers to within
\(D=\gamma m+2\) of one reference. Define \(S(x)\) by their radial
predictions as above. If \(M\) is the number of these high rows, the bound on
\(\Pr(i\in S)\) applied to the approximating profiles gives
\(\mathbb E|S|\ge\varepsilon M/4\) for all large \(n\).
An unordered pair in \(S\) without a directed center discrepancy
gives a full radial square and hence at least one erroneous indicator.
Thus
\[
 \mathbb E\binom{|S|}{2}\le D M+4\tau_n\binom M2 .
\]
Since \((\mathbb E|S|)^2-\mathbb E|S|\le
2\mathbb E\binom{|S|}{2}\), we obtain
\((\varepsilon^2/16-4\tau_n)M\le2D+1\) whenever \(M>0\).
Let \(n\to\infty\) and then \(\gamma\downarrow0\). The fraction of
high rows tends to zero for each \(\varepsilon>0\), proving stability.

The exact bound also applies block by block. Suppose the directions
are partitioned into \(o(n)\) blocks. In each block assume that after
fixing all outside bits, each row in the block depends only on Hamming
distance to a center on the other block coordinates. The centers and
profiles may depend on the frozen bits. Each fixed slice satisfies
the finite radial bound at the block size. Blocks of bounded size
contain \(o(n)\) directions altogether, and the uniform error on
the remaining blocks tends to zero as the size cutoff increases.
Averaging over the frozen bits proves the half-density bound.

## Finite replay

Run *radial_rows.py* and compare stdout with *radial_rows.txt*.
The replay independently verifies the joint distance counts by vertex
enumeration and the parity estimates by enumerating all weight profiles
at the indicated small dimensions. It also finds exact finite radial-row
optima. For each axis a candidate row records its edge count and the
set of faces on which both parallel edges occur. A translation of
the whole cube sets the first row center to zero. A tuple is feasible
exactly when these face sets are pairwise disjoint. For each axis the
replay keeps one maximum-weight representative of each face set and
discards candidates dominated by heavier or equal-weight rows with
smaller face sets. An alternating row gives half the edges with an
empty face set. The search exhausts the remaining tuples with an
upper bound from each remaining axis's best compatible row. A separate
vertex-level check verifies every reported maximizing tuple.

The radial maxima in dimensions two through six are 3, 9, 24, 55 and
130 edges. The unrestricted maximum in \(Q_5\) is 56 by the
earlier exact five-dimensional census, so every five-dimensional
maximizer has at least one nonradial row.
