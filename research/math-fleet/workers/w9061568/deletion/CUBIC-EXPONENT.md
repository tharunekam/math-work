# A uniform exponent for mixed conic and cubic triples

Let $X,Y$ be fixed irreducible nonlinear plane curves of degree at most three over the reals, geometrically irreducible after complexification. Let $A\subset X$, $B\subset Y$, and let $V$ consist of centers external to both curves. Each of the three sets has at most $n$ points, and every real line contains at most four centers. Let $I$ count ordered triples $(x,y,v)\in A\times B\times V$ with distinct collinear entries. Under these hypotheses, $I=O(n^{19/10})$, with an absolute implicit constant.

## The incidence estimate

First treat distinct $X,Y$, and the residual correspondence when $X=Y$ is a cubic. The construction, the singular cases, and the independent review appear in [CUBIC-CORRESPONDENCES.md](CUBIC-CORRESPONDENCES.md) and [CUBIC-REVIEW.md](CUBIC-REVIEW.md). Here are the inputs needed from that argument.

- Exceptional centers contribute $O(n)$ triples. After their removal, the ordered pairs of centers exceptional for composition contribute $O(n^2)$ two-step chains, including the diagonal pairs.
- The remaining chains project to incidences between at most $n^2$ real endpoint pairs and at most $n^2$ distinct real plane curves of degree at most $D=108$. Their complex closures are irreducible and distinct, so no two share an irreducible component. Each curve represents a bounded number of ordered center pairs. Each incidence supports a bounded number of intermediate points for each such center pair.
- A generic real projection preserves the finite endpoint set and distinctness of the complex curve images. A real curve having only isolated real points can be counted separately. Each such point on a complex irreducible real plane curve is singular, and Bézout bounds the number of singular points by $D(D-1)$. Their contribution is $O(n^2)$. All bounds above depend only on the fixed maximum input degree of three.

Set $N=n^2$. In the real projective coefficient space, every nonzero polynomial of degree at most $D$ determines a point by listing the coefficients of all monomials of degree at most $D$, up to scale. The entire coefficient space is an algebraic parameter variety of dimension $s=\binom{D+2}{2}-1$ and degree one. Thus the curves belong to an $s$-dimensional family in the precise sense of Sharir and Zahl. Theorem 1.3 bounds the incidences of $m$ points with $q$ of these curves by

$$
O_{s,D,\varepsilon}\!\left(m^{2s/(5s-4)}q^{(5s-6)/(5s-4)+\varepsilon}\right)
+O_D\!\left(m^{2/3}q^{2/3}+m+q\right).
$$

The complexity parameter of their family equals one. The theorem requires distinct curves without a shared irreducible component, as supplied above. See Definition 3.1 and the precise form of Theorem 1.3 in §3.2 of [Sharir and Zahl, *Cutting Algebraic Curves into Pseudo-segments and Applications*](https://arxiv.org/pdf/1604.07877).

Both $m$ and $q$ are at most $N$. Choose the positive constant $\varepsilon=1/(25s-20)$. The exponent of $N$ in the first term is strictly below $7/5$, since

$$
\frac75-\frac{7s-6}{5s-4}=\frac{2}{25s-20}.
$$

The remaining terms are $O(N^{4/3}+N)$. Thus the total number of two-step chains is $O(n^2+N^{7/5})=O(n^{14/5})$. If $d(y)$ counts the triples centered on an intermediate point $y\in B$ after the exceptional centers were removed, this chain count equals $\sum_{y\in B}d(y)^2$. Cauchy–Schwarz gives

$$
\left(\sum_{y\in B}d(y)\right)^2
\leq |B|\sum_{y\in B}d(y)^2
=O(n^{19/5}).
$$

Restoring the $O(n)$ exceptional triples proves the claimed exponent. When $X=Y$ is an irreducible conic, the chord involution argument gives the same bound directly. See [CONIC-SECANTS.md](../CONIC-SECANTS.md).

The argument proves a mixed incidence bound for selected low-degree curves and arbitrary external centers. Its application to every configuration of four-point lines still requires a mechanism forcing sufficiently many points onto such curves. Green's Problem 69 supplies one conjectural mechanism. See [Green, *100 Open Problems*, Problems 69 and 71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).

## Weights for many covered components

Assign covered points disjointly to their nonlinear geometrically irreducible components. Write $A_i$ for the assigned sets, $m_i=|A_i|$, $1\le i\le k$, and $\sum_i m_i\le n$. The centers comprise the final remainder $R$, disjoint from every selected curve. Take $k\ge1$. Set
$$
 a=\frac{2s}{5s-4},\qquad b=\frac{5s-6}{5s-4},\qquad e=\frac1{25s-20}.
$$

For an ordered pair $i,j$, Cauchy–Schwarz sums over the $m_j$ intermediate points. There are at most $m_i^2$ endpoint pairs and at most $n^2$ distinct center pairs. A bounded number of exceptional centers per ordered curve pair cost $O(n)$ original triples, since choosing an endpoint and a center leaves at most three partner points on the nonlinear curve. A bounded number of intrinsic singularities or mutual intersection points, if discarded from either endpoint set, also cost $O(n)$ triples. Fix such an endpoint and a center and again intersect their line with the nonlinear partner curve. For each remaining center $v$, at most a bounded number of $w$ are exceptional for composition, including $w=v$. Each such pair gives at most $9m_j$ chains, since each of the two exterior-center lines through an intermediate point has at most three possible distinct endpoints. This bounds their joint contribution by $O(nm_j)\le O(n^2)$ chains. For a good pair with coinciding chord lines, the common line is $vw$ and contains at most three possible intermediate points on the nonlinear curve. This gives bounded multiplicity for the endpoint incidence. The $O(n^2)$ isolated-real-point contributions have the same size as the linear curve-count term in Sharir–Zahl.

Taking square roots of the incidence bound term by term bounds the original triple count per pair by an absolute constant times
$$
 n + m_j^{1/2}\bigl(m_i^a n^{b+e}
            +m_i^{2/3}n^{2/3}+m_i+n\bigr).
$$

This bound applies to distinct components and to the residual self-cubic. Summing over even all $k^2$ ordered pairs gives
$$
 O\bigl(nk^2+
 n^{a+b+e+1/2}k^{3/2-a}
 +n^{11/6}k^{5/6}
 +n^{3/2}k^{1/2}+n^{3/2}k^{3/2}\bigr).
$$
Indeed $\sum_j\sqrt{m_j}\le\sqrt{kn}$, and $\sum_i m_i^u\le k^{1-u}n^u$ for $0<u\le1$. There are at most $k$ omitted self-conic terms, each $O(n^{19/10})$. Here $a+b+e=7/5-e$ and $a>2/5$. At $k=O(n^{1/11}\log n)$ the main term is $o(n^2)$. Every secondary term, including $O(kn^{19/10})$ from the self-conics, is $o(n^2)$ as well.

Whenever a cubic contains at least $n^{10/11}/\log n$ points of the current remainder, remove every remaining point on that cubic. There are $O(n^{1/11}\log n)$ selected cubics and at most three times as many components. Real linear components carry at most four points each by the five-free hypothesis on the original set. A component not defined over the reals carries boundedly many real points by intersection with its conjugate. Their $O(k)$ points account for $O(kn)$ original four-point lines, by choosing a second point on each line. The growing-cover estimate gives $o(n^2)$ original four-point lines wholly in the covered set. See [REAL-CURVES.md](../REAL-CURVES.md). A remaining line having at least two assigned covered points and at least one exterior point contributes to the mixed count above. Every other original four-point line retains at least three residual points. Selecting one unordered triple from each gives an injection, since a pair of distinct points determines its line. If the original set had at least $\delta n^2$ four-point lines, the remainder therefore has at least $(\delta-o(1))n^2$ proper collinear triples and at most $n^{10/11}/\log n$ points on each real cubic. The five-free hypothesis gives $3\operatorname{Tri}(R)\le 2\binom{|R|}{2}$, so the remainder has linear cardinality for fixed positive $\delta$.
