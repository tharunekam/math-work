# Why the first partial-fraction identity allows all 666 pairs

For a 37-point complex configuration with distinct points, write \(b_a=1/p'(a)\), where \(p(z)=\prod_a(z-a)\). The geometric edge vectors are \(s_{ac}=(a-c)b_a b_c\). Changing the sign convention leaves their directions unchanged. They are nonzero and skew-symmetric, and the derivative test predicts at \(c\) those pairs \(a,b\) for which \(s_{ac},s_{bc}\) are real multiples. For every \(c\), their sum over \(a\) is zero. On every four points, general position also forces the three products associated with the three perfect matchings to have pairwise different directions modulo real scalar, by the nonreality of the cross ratios.

The row-sum identity, the four-point nonparallelism condition, and the edge-disjoint clique condition together allow **every one of the 666 pairs to be covered**. Here is an explicit obstruction to deriving the sought limit of 642 from only these facts.

## An abstract skew array

Take the integers modulo 37. Translate each of the following six ordered triples by every group element:

\[
(0,1,3),\ (0,4,9),\ (0,6,18),\ (0,7,20),\ (0,8,22),\ (0,10,21).
\]

In each starter form the three shorter cyclic distances. The six resulting triples of distances are respectively \(\{1,2,3\},\{4,5,9\},\{6,12,18\},\{7,13,17\},\{8,14,15\},\{10,11,16\}\), partitioning \(1,\ldots,18\). Translating a pair of each distance runs through all 37 such pairs exactly once. The 222 translated triples therefore form a Steiner triple system: each pair belongs to exactly one triple.

Index the triples by \(i=0,\ldots,221\), set \(e_i=i+443i^2\), and put \(t=\exp(i_{\mathbb C}\pi\sqrt2)\), where \(i_{\mathbb C}^2=-1\). Orient each triple cyclically. Give each oriented edge in triple \(i\) the vector \(t^{e_i}\) and its reverse the negative vector. This defines a nonzero skew array on the complete graph.

* At a fixed vertex each incident triple contributes two opposite vectors, giving exact row sum zero.
* Two incident edges have the same direction modulo real multiples exactly when they belong to the same triple. Indeed distinct exponents have nonreal phase ratio since \(\sqrt2\) is irrational. For a pair \(a,b\), the unique third point \(c\) in its Steiner triple supplies the only equal-direction pair at a center. Thus all 666 pairs are covered, each once.
* Sums \(e_i+e_j\) determine the unordered pair of indices, allowing repetition. Reduction modulo 443 recovers \(i+j\) because this sum is at most 442. Subtraction recovers \(i^2+j^2\), hence \(ij\). On four distinct vertices, two different perfect matchings cannot have identical multisets of Steiner triple labels. For example, equality for matchings \(ab,cd\) and \(ac,bd\) would either force both \(abc\) and \(bcd\) to be triples, sharing \(bc\), or force both \(abd\) and \(acd\) to be triples, sharing \(ad\). The three product exponents are consequently distinct, so their phases are pairwise nonparallel. This verifies the indicated four-point exclusion on all 66,045 four-sets.

This array cannot come from any complex point configuration with the geometric formula for \(s\). Such vectors must satisfy

\[
s_{ab}s_{cd}-s_{ac}s_{bd}+s_{ad}s_{bc}=0.
\]

This is the elementary difference identity for \(a,b,c,d\), multiplied by \(b_a b_b b_c b_d\). In the model each summand has modulus one. If three unit vectors sum to zero they form a centered equilateral triple: taking the squared modulus of the sum of two shows their angular difference is \(2\pi/3\) or \(4\pi/3\). The ratio of any two of our signed terms has the form \(\pm t^m\) with nonzero integer \(m\); it cannot be a root of unity. Thus the identity fails on every four-set. This is an angular countermodel to the listed necessary conditions. It makes no assertion of actual plane points, of no-rainbow five-sets, or even of a geometric direction array before the weights are applied.

## All the genuine moment identities recover the geometric vectors

There is a sharp distinction between the first balance equation and the full partial-fraction system. For arbitrary distinct complex labels \(z_a\), comparing the leading coefficients in Lagrange interpolation gives

\[
  \sum_a \frac{z_a^j}{p'(z_a)}=0\qquad(0\le j\le35).
\]

Thus the geometric array has \(\sum_a s_{ca} z_a^j=0\) for \(0\le j\le34\). Conversely let \(S\) be a nonzero complex skew array satisfying these row moments for all of those exponents. The \(35\times37\) Vandermonde matrix has rank 35, so its nullspace has dimension two. The two independent vectors \((b_a)_a\) and \((z_a b_a)_a\) belong to the nullspace. Each row therefore has the form \(S_{ca}=(A_c+B_c z_a)b_a\). The diagonal condition forces \(A_c=-B_c z_c\). Skew symmetry and \(z_a\ne z_c\) give \(B_c b_a=B_a b_c\), so all \(B_c/b_c\) equal a fixed scalar. This proves that \(S_{ca}\) is a single nonzero scalar multiple of \((z_a-z_c)b_c b_a\).

Consequently retaining all the row moments retains the geometric edge vectors themselves. The explicit model demonstrates that retaining only the zeroth moment and the clique exclusions loses essential determinant information. The source finite check verifies the Steiner incidences, cancellation pairs, and distinct matching-product exponents exhaustively. This ordinary obstruction leaves the 37-point geometric bound and registered \(P.H3\) open.
