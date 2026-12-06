# Mean retained degree from prescribed tile separations

Let a partition of \(Q_n\) into coordinate subcubes have tile-volume distribution \(p_T=2^{-d_T}\), with \(d_T\) the number of prescribed literals. Let \(D=\sum_Tp_Td_T\). This equals both the mean retained degree of the graph between tiles and the base-two Shannon entropy of the identity of the tile at a uniform cube vertex.

Suppose the separations of distinct tiles lie in \(m\) prescribed positive integer values. Then
\[
 D\ \le\ \log_2\sum_{j=0}^{\min(m,n)}2^j {n\choose j}.
\]
The same assertion holds if separations lie in a prescribed set of \(m\) nonzero residues modulo a prime \(p\); the number of distinct integer values may be unbounded. Thus an odd-separation partition has mean degree at most \(\log_2(2n+1)\). These assertions do not require geometric irreducibility, a bound on the number of fixed coordinates of a tile, or a coordinate-block presentation.

To prove the rank bound, write \(u_i^0(T),u_i^1(T)\) for the two literal indicators. The separation of \(T,U\) is \(\sum_{i,b}u_i^b(T)u_i^{1-b}(U)\). Form the matrix \(\prod_{a\in S}(a-\operatorname{sep}(T,U))\) over the rationals or the prime field as appropriate. It is diagonal with nonzero diagonal. For fixed \(U\), its column as a function of \(T\) is polynomial of degree at most \(m\) in the literal indicators. Each is idempotent and the two alternatives in one coordinate multiply to zero. The surviving monomials are indexed by at most \(m\) physical coordinates, with a sign choice at each. The number of tiles is at most the number of such monomials. Entropy is bounded above by the logarithm of the number of tiles.

A binary version handles prime powers efficiently. Let \(J\) be any finite set of bit positions and suppose that every distinct-pair separation has a one in at least one bit in \(J\). Take \(m=\sum_{j\in J}2^j\) in the same bound. Over the binary field use the product of \(1+\binom{\operatorname{sep}}{2^j}\) for \(j\in J\). The binomial coefficient is the \(2^j\)-th elementary symmetric polynomial in the zero-one coordinate-conflict indicators and equals the \(j\)-th binary digit modulo two, by expanding \((1+z)^{\operatorname{sep}}\) in characteristic two. In particular, a partition with \(D/\log n\to\infty\) must contain distinct tiles of separation divisible by every fixed prime power \(2^a\) and every fixed prime \(p\), eventually for each modulus.

These bounds have a hereditary version useful when exceptional separations are localized. Choose \(k\) physical coordinates hitting the opposed-literal set of every pair which violates the chosen separation test. Fix a random assignment of these coordinates. Surviving tiles have no conflict on a fixed coordinate, preserve their full separation on the remaining coordinates, and partition the associated facet. The conditional entropy of the tile in that facet is at most the logarithm of the rank bound \(R(n-k)\) there. For a fixed tile \(T\), its conditional entropy contribution at a point in \(T\) equals its remaining codimension. Averaging gives
\[
 D\ \le\ \sum_{i\ \mathrm{chosen}}\Pr(\text{the root tile fixes }i)+\log_2 R(n-k).
\]
For the odd test this upper bound is at most \(k+\log_2(2(n-k)+1)\). Thus superlogarithmic mean degree for an admissible partition forces a large hitting number for the physical disagreement sets of its even-separation pairs; every such pair in the admissible class has separation at least four.

There is a quantitative form without an exact hitting set. Draw \(T,U\) independently from any one subfamily with any probability weights. Call a distinct pair bad if it fails the test with rank bound \(R(n)\). Its complement graph on distinct pairs has clique number at most \(R(n)\) by the same rank argument applied to every subfamily. Hence
\[
 \Pr(T=U)+\Pr(T,U\text{ are a bad distinct pair})\ \ge\ 1/R(n).
\]
Indeed maximize the complementary graph's ordered edge probability on the probability simplex. If two nonadjacent positive-mass labels remain, merge their masses on the one of greater weighted neighbor mass; the objective does not decrease. The final distribution is supported on a clique and its collision probability is at least the reciprocal of its size. In particular, on a regular tiling of codimension \(r\) the lower bound for a bad distinct pair is \(1/R(n)-2^{-r}\). These are restrictions on candidate constructions in the patterned partition class, not on arbitrary square-free subgraphs.

## The sharpened binary rank bound

For odd separation alone the following upper bounds hold for the number of tiles on \(n\) physical axes:
\[
 R_{\mathrm{odd}}(n)=
 \begin{cases}
 2n+1&n\equiv0\pmod4,\\
 2n&n\equiv1\pmod4,\\
 2n-1&n\equiv2,3\pmod4 .
 \end{cases}
\]
Use \(R_{\mathrm{odd}}(0)=1\) as usual. Each literal vector \(u=(u^0,u^1)\) is singular for the binary quadratic form \(Q(a,b)=a\cdot b\), and its associated bilinear pairing with another literal vector is the separation parity. For \(m\) such vectors \(u_i\) with all off-diagonal pairings one, \(Q(\sum_i x_i u_i)=\binom{|x|}{2}\bmod2\). For even \(m\) their bilinear Gram matrix \(I+J\) is invertible. If \(m=2n\), the two quadratic forms are isomorphic and their signed sums must agree. The ambient sum is \(2^n\) by summing over \(b\). The word-weight sum is \(\operatorname{Re}(1+i)^{2n}+\operatorname{Im}(1+i)^{2n}\); it is negative when \(n\equiv2,3\bmod4\). Finally \(2n+1\) vectors would have a linear relation comprising all vectors, as the Gram matrix then has kernel generated by the all-ones vector. Applying \(Q\) to this relation forces \(\binom{2n+1}{2}\) even. Together these give the stated bounds, which also apply to surviving subfamilies on fixed-coordinate facets.

The coefficient one in the odd-separation entropy estimate is sharp. A complete binary tree of depth \(h\) using a distinct physical variable at each internal node has \(2^h-1\) variables and a partition into \(2^h\) leaves of codimension \(h\). Two distinct leaves oppose exactly on the coordinate at their first branching point.

## Directional second moment

Write \(p_i\) for the retained fraction of direction \(i\), \(C=\sum_Tp_T^2\), and \(s\) for the separation of two independently volume-weighted tiles. Each fixed-literal sign in direction \(i\) has mass \(p_i/2\): every retained \(i\)-edge has one endpoint of each sign, and a tile fixes \(i\) precisely at an endpoint of such an edge. Consequently
\[
 \tfrac12\sum_i p_i^2=\mathbb E s\ge 1-C.
\]
For an admissible partition the contact clique bound \(n+1\) and the odd-separation bound above strengthen this to
\[
 \tfrac12\sum_i p_i^2\ \ge\ 1+\frac2{n+1}+\frac1{R_{\rm odd}(n)}-4C.
\]
Indeed \(s\) is at least the distinct-tile indicator plus twice the indicator of distinct noncontacting tiles plus the indicator of positive even separation. Apply the weighted bad-pair inequality separately to the contact and odd tests. In a direction-transitive \(r\)-regular example \(p_i=r/n\) and \(C=2^{-r}\). Combined with the proved boundary estimate \(r^2+r\le4n\), the elementary bound already forces
\[
 (r^2+r)/4\ \le\ n\ \le\ r^2/\bigl(2(1-2^{-r})\bigr).
\]
Thus an infinite family of regular examples with equal directional densities and unbounded dimension would necessarily have degree of order \(\sqrt n\), giving a superlogarithmic lower bound. Existence of that family is open here.
