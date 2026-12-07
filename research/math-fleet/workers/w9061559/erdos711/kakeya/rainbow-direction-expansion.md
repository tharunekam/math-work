# Modular progression expansion for directions with few equal sums

Fix integers \(g\ge2\), \(n\ge1\), a prime \(p>n\), and \(2\le k\le p\). Let \(D\subseteq\{1,\ldots,n\}\), and suppose \(A\subseteq\mathbb F_p\) contains a \(k\)-term arithmetic progression of common difference \(d\) for every \(d\in D\). Write \(m=|D|\), \(a=|A|\). All constants below may depend on \(g\) alone.

Define \(\nu_g(D)\) as the maximum number of mutually disjoint configurations in \(D\), each consisting of two disjoint \(g\)-element subsets with equal **integer** sums. Each configuration uses \(2g\) different directions. Then

\[
(k-1)\bigl(m-2g\nu_g(D)\bigr)\le C_g a^{1+1/g}.
\tag{1}
\]

This uses every adjacent pair of every progression. It works for any prime \(p>n\), including primes between \(n\) and \(2n\).

## Proof of the finite estimate

Take a maximum family of disjoint configurations and remove all its directions. The remaining set \(D'\) contains no such configuration. Partition \([1,n]\) into at most \(g\) consecutive intervals with at most \(\lceil n/g\rceil\) integers each. The difference of any two \(g\)-term sums from one interval has absolute value at most \(g(\lceil n/g\rceil-1)<n<p\).

For one interval let \(E\) be its surviving directions. For each \(d\in E\) choose a progression \(x_d+j d\) in \(A\), \(0\le j<k\). Make two copies of \(A\) the parts of a bipartite graph. For every \(d\) and \(0\le j<k-1\) draw an edge of colour \(d\) from \(x_d+jd\) in the left copy to \(x_d+(j+1)d\) in the right. Equality of both endpoints forces equality of differences and then indices, since \(d\ne0\) modulo \(p\) and \(k\le p\). For a fixed \(d\) each left endpoint and each right endpoint occurs at most once. The graph is therefore simple, properly edge-coloured, and has exactly \((k-1)|E|\) edges.

A rainbow cycle of length \(2g\) would use \(2g\) distinct directions. Summing displacements around it equates the sum of its \(g\) alternating colours to the sum of the other \(g\) colours modulo \(p\). The interval-width bound lifts the congruence to equality of integers, contradicting the definition of \(D'\). Janzer's rainbow Turán theorem now bounds the edges by \(J_g(2a)^{1+1/g}\). Summing over the intervals proves (1), with \(C_g=g2^{1+1/g}J_g\).

The interval split matters for a modulus close to \(n\). Modulo 11, the four edges with differences \(9,1,7,4\) and respective starting points \(0,8,8,0\) form a rainbow four-cycle. The alternating sums are 16 and 5.

## Two consequences for the integer-power reduction

**A necessary condition for any failure.** Suppose \(m>ba\) for some integer \(b\ge1\). Since \(m\le n\), equation (1) gives

\[
\frac{m-2g\nu_g(D)}m
\le \frac{C_g n^{1/g}}{(k-1)b^{1+1/g}}.
\tag{2}
\]

For a fixed power budget \(j\ge2\), take \(g=j\). If \(kb\asymp n^{1/j}\) and \(b\to\infty\), the fraction in (2) is \(O_j(b^{-1/j})\). Thus in any violating family, disjoint equal sums of exactly \(j\) directions on each side cover all but this fraction of \(D\). The constants in \(kb\asymp n^{1/j}\) can be chosen to meet the registered budget \((nkb+1)^j\le n^{j+1}\).

**A verified family with large direction sets.** Suppose \(D\) is a \(B_g\)-set of integers, meaning that its \(g\)-term multisums determine their summands up to reordering. Then \(\nu_g(D)=0\), and counting multisums gives

\[
\binom{m+g-1}{g}\le g(n-1)+1,\qquad m\le(g!gn)^{1/g}.
\]

For \(m>0\), (1) therefore yields

\[
\frac m a\le C_g^{g/(g+1)}
\frac{m^{1/(g+1)}}{(k-1)^{g/(g+1)}}.
\tag{3}
\]

Use the displayed upper bound on \(m\) in (3) and take the ceiling as \(b\). It works uniformly for every \(B_g\) direction set \(D\subseteq[1,n]\), every selection of starts, and every supporting \(A\). In particular

\[
kb\ll_g k+(k n^{1/g})^{1/(g+1)}.
\]

For any fixed \(j\) and \(g\) with \(g(g+1)>j\), choose \(k=\lceil n^\alpha\rceil\) where

\[
0<\alpha<\min\{1/j,\,(g+1)/j-1/g\}.
\]

Then \(kb=o(n^{1/j})\), so the registered power budget holds for all sufficiently large \(n\). The Bose–Chowla construction gives genuine \(B_g\)-sets of order \(n^{1/g}\). For example, \(j=25\), \(g=5\), and \(\alpha=1/50\) permit such families of order \(n^{1/5}\), with \(kb\ll n^{11/300}\). The unrestricted hypothesis also includes sets with many balanced equal sums. Equation (2) supplies a necessary condition on those sets.

## An elementary proof of the growing-length partial case

When the modulus can be chosen, take a prime \(p>kn\). For a \(B_g\)-set the estimate

\[
(k-1)m\ll_g \log(2n)\,a^{1+1/g}
\tag{4}
\]

has an elementary proof. Split \([1,n]\) into \(O_g(\log(2n))\) intervals \([v,v+w]\) with \(gw<v\), for example by taking the integer points in consecutive real intervals with endpoints \((1+1/(2g))^i\). Form the same graph in one interval.

Suppose a simple cycle of length \(2h\le2g\) uses a colour \(d\) twice, at distinct progression indices \(j,j'\). Its two left endpoints differ modulo \(p\) by \((j-j')d\). A path on the cycle between the two left endpoints uses equally many positive and negative displacements, at most \(g\) of each. Their signed integer sum \(T\) therefore has \(|T|\le gw<v\). Choosing the path orientation to fit the endpoint difference gives \((j-j')d\equiv T\pmod p\). Since \(|(j-j')d-T|\le(k-2)n+gw<kn<p\), this is integer equality. The nonzero multiple of \(d\ge v\) cannot have magnitude below \(v\). Thus all colours on the cycle are distinct. The alternating \(h\)-sums also agree in the integers since their difference has magnitude at most \(gw<p\). A \(B_g\)-set forbids such equality for every \(h\le g\), by adding the same \(g-h\) terms on both sides. The graph has girth greater than \(2g\).

For completeness, a graph with \(V\) vertices and \(e>0\) edges has a nonempty subgraph of minimum degree at least \(e/V\), by iteratively deleting lower-degree vertices. If that minimum degree is \(\Delta\ge2\), breadth-first search to depth \(g\) discovers at least \((\Delta-1)^g\) vertices in a graph of girth greater than \(2g\). Thus \(e\le V(1+V^{1/g})\); the case \(e/V<2\) satisfies the same bound. Apply this with \(V=2a\) and sum over the intervals to obtain (4). Its logarithmic factor is absorbed by the strict power margins in the choice of \(\alpha\).

## Relation to earlier work

Keevash, Mubayi, Sudakov and Verstraëte explicitly relate bipartite Cayley graphs and disjoint equal-sum relations in their treatment of rainbow Turán numbers. Janzer proved the fixed even-cycle estimate used in (1). The specialization here selects the actual edges occupied by the given progressions and translates the estimate into the budget of Erdős 711(i). The earlier worker note on packed cycles starts with one edge per row and obtains variable-length signed relations for an actual deficient interval. The present estimate concerns arbitrary modular progression starts, retains \(k-1\) edges per row, and gives exactly \(g\) terms on each side.

- O. Janzer, *Rainbow Turán number of even cycles, repeated patterns and blow-ups of cycles*. [Paper](https://arxiv.org/abs/2006.01062)
- P. Keevash, D. Mubayi, B. Sudakov and J. Verstraëte, *Rainbow Turán problems*, especially Section 3 and its account of Bose–Chowla \(B_g\)-sets. [Paper](https://www.math.cmu.edu/~mubayi/papers/rainbowturan.pdf)
