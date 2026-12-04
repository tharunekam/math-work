# Conditional certificates on arbitrary families of direction sites

The two perturbation arguments in global-short-certificate-noise-obstructions.md
also apply to conditioning sets that need not be coordinate faces. In
direction \(i\), represent each undirected edge by its endpoint with
\(i\)-bit zero. A test is a pair \((i,Y)\), where \(Y\) is any set of
such sites. Fix a family of \(M=M_n\) tests before drawing the random
perturbation and put \(s=\min |Y|\). Tests may depend on the input graph.

In the biased vertex-gauge construction, fix \(j\ne i\). Partition the
\(i\)-sites into pairs differing in \(j\); choose at most one site of
\(Y\) in each pair, giving a subset \(Y'\) of size at least \(|Y|/2\).
The witnessing \(ij\)-squares are vertex-disjoint across \(Y'\).
Each site's probability of a prescribed odd sign pattern is at least
\(2\varepsilon^4\). Use one pattern permanently blocking its \(i\)-edge
and another retaining that edge. The exponential lower-tail bound gives
a simultaneous failure probability at most
\[
 2M\exp(-\varepsilon^4 s/8)
\]
for having at least \((\varepsilon^4/2)|Y|\) edges in each state in
every test. The blocked edges stay absent under any square-free
completion. This threshold depends on the logarithm of the family size.
It also applies along with the directional-bias concentration in the
companion proof when the displayed failure probability tends to zero.

For the sparse-patch construction, greedily pack test representatives
at pairwise distance at least nine. Each choice rules out at most
\(B_8(n)=\sum_{h=0}^8\binom nh\) candidate centers. The probability of
a usable mark with the desired direction and bit is at least
\(1/(4n^6)\) for large \(n\), independently on the packed centers.
The probability of missing either state in any test is therefore at most
\[
 2M\exp\!\left(-\frac{s}{4n^6 B_8(n)}\right).
\]
If \(s\gg n^{14}\log(2M)\), this tends to zero. Before greedy completion
the conditional densities on all these sets also differ from the input by
at most \(16n^{-3}\) with probability tending to one. Indeed the two
endpoints of all test edges form a set of size \(2|Y|\). Its distance-two
neighborhood has size at most \(2n^2|Y|\), containing at most
\(4|Y|/n^3\) marks except with probability \(\exp(-c|Y|/n^3)\) for
an absolute \(c>0\). Their squares touch at most \(16|Y|/n^3\) of the
tested matching edges. A union bound gives the assertion. Completion
can only increase these conditional densities.

For example take all nonempty affine flats of the \((n-1)\)-bit site
space, in every possible direction, above a chosen dimension threshold.
There are at most \(n2^{n(n-1)}\) possible tests, since an offset and
\(n-1\) spanning vectors specify any affine flat. Dimensions at least
\(\lceil\log_2(16n^2/\varepsilon^4)\rceil\) suffice for constant
fractions in the odd-face construction. Dimensions at least
\(\lceil17\log_2 n\rceil\) suffice for both states in the sparse
near-extremal construction. In particular, parity queries cannot give
a monochromatic leaf with more free dimensions in these examples.
A conditioning set selected after seeing the perturbed graph has only
the guarantees established for the predeclared family containing it.
The sparse construction permits almost-constant tests, and the odd-face
construction starts with a density excess that tends to zero.
