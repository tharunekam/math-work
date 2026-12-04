# Composite parabola graphs and their integer lifts

Let \(A\subset\mathbb Z/n\) and \(P(A)=\{(x,x^2):x\in A\}\). The field construction is the Erdős–Turán parabola. Over a composite residue ring, zero divisors severely reduce the size of a Sidon subgraph, even when one passes directly to integers and allows carries. Here Sidon means distinct unordered two-term sums, including doubled marks. [Eberhard and Manners, Construction 1](https://doi.org/10.37236/11191)

## Modular graphs

A collision is equivalent to four corners \(x,x+D,x+E,x+D+E\) in \(A\), with \(D,E\ne0\bmod n\) and \(2DE=0\bmod n\). Indeed the sums of opposite vertices already agree in the first coordinate, and the alternating sum of their squares is \(2DE\). Conversely any pair-sum collision in the graph can be written in this form. Equal corners are allowed, for example when \(D=E\).

For \(n=pq\) with distinct odd primes, each nonzero step must be nonzero in exactly one CRT coordinate, and the two steps have disjoint supports. Hence \(P(A)\) is Sidon precisely when \(A\), viewed as a bipartite edge set between \(p\) and \(q\) vertices, contains no 4-cycle. Its exact maximum is the corresponding Zarankiewicz number. With \(m=|A|\), counting pairs of neighbors on each side gives
\[
m\le\min\left\{\frac{q+\sqrt{q^2+4qp(p-1)}}2,\
                 \frac{p+\sqrt{p^2+4pq(q-1)}}2\right\}.
\]
Indeed if the \(q\) column degrees are \(c_j\), \(\sum_j c_j(c_j-1)\le p(p-1)\) and \(\sum_jc_j^2\ge m^2/q\). The other estimate follows by exchanging the sides. This is the classical rectangle-counting method. [Kővári, T. Sós and Turán (1954)](https://doi.org/10.4064/cm-3-1-50-57)

For \(q\ge\binom p2\), the exact maximum is \(q+\binom p2\). The upper bound follows from \(c_j-1\le\binom{c_j}2\) and uniqueness of each row pair. It is attained by assigning one degree-two column to each unordered row pair, then filling every other column with a single entry. For any coprime factorization \(n=uv\), a CRT rectangle is still forbidden for every polynomial graph: polynomial values decompose coordinatewise. The converse used both prime factors and the quadratic field parabola.

For \(n=2p\) with \(p\) odd prime, opposite inputs \(x,x+p\) give identical doubled marks. Conversely a set containing at most one representative of each residue modulo \(p\) has no forbidden pair of steps: \(2p\mid2DE\) requires \(p\mid D\) or \(p\mid E\). Thus the exact maximum is \(p\).

For odd \(p\) and \(n=p^2\), a collision must have both \(D,E\) divisible by \(p\). It lies entirely in one residue class modulo \(p\), and within that class the quadratic graph is affine-linear in the last digit. Consequently the exact maximum is \(p\,s_{\rm cyc}(p)\), where \(s_{\rm cyc}(p)\) is the largest cyclic Sidon subset of \(\mathbb Z/p\).

For odd \(p\) and \(n=p^3\), a collision needs both steps divisible by \(p\) and one step divisible by \(p^2\). Fix one residue class modulo \(p\) and let \(m_j\) be the occupancies of its \(p\) finer classes modulo \(p^2\). All ordered differences with nonzero increment divisible by \(p^2\) must be distinct within the outer class. A repeat gives exactly the forbidden rectangle, and every collision has such a side. Thus \(\sum_jm_j(m_j-1)\le p-1\). Using \(2(m_j-1)\le m_j(m_j-1)\) gives at most \(p+(p-1)/2\) marks per outer class. Attain this by taking the mark \(a+pj\) in every fine class \(0\le j<p\) of the outer class \(a\in[0,p-1]\), and adding \(a+pj+(j+1)p^2\) for \(0\le j<(p-1)/2\). The resulting ordered nonzero increments divided by \(p^2\) are precisely the distinct residues \(\pm1,\ldots,\pm(p-1)/2\). The exact maximum is \(p(3p-1)/2\).

## The obstruction persists for ordinary integer marks

Take composite \(n=pd\), \(p\) its smallest prime divisor. Write \(A\subset\{0,\ldots,n-1\}\). Allow any digits \(0\le y_x<n\) which preserve congruences modulo \(d\): \(x\equiv x'\bmod d\) implies \(y_x\equiv y_{x'}\bmod d\). This includes canonical representatives of every integer polynomial modulo \(n\). Consider the actual integer marks \(B=\{x+n y_x:x\in A\}\subset[0,n^2-1]\). Adding \(1\) puts them in \([1,n^2]\).

Inside one residue class modulo \(d\), a difference of two distinct marks has the form \(d(i+nj)\), where \(0<|i|\le p-1\) and \(|j|\le p-1\). The same list of at most \(C=(2p-2)(2p-1)\) ordered differences works for all \(d\) classes combined. If \(B\) is an ordinary Sidon set, all of these realized ordered differences are distinct. For class sizes \(m_c\) and \(m=|B|\), it follows that
\[
\sum_c m_c(m_c-1)\le C,\qquad
m\le\min\left\{d+(p-1)(2p-1),\
   \frac{d+\sqrt{d^2+4dC}}2\right\}
\le d+2p\sqrt d .
\]
The first bound again uses \(2(m_c-1)\le m_c(m_c-1)\). The second uses Cauchy–Schwarz. This proof uses the actual integer differences, so the choice of carries cannot invalidate it.

When \(n=pq\) with \(q\) an odd prime and fixed \(p\ge2\), the upper bound is \(q+O(p^2)\). The quadratic graph attains \(q\) ordinary marks by taking \(A=\{0,\ldots,q-1\}\). Any equality of integer pair sums forces equality of the two first-digit sums: they are congruent modulo \(n\) and lie in \([0,2q-2]\), of width less than \(n\). The second-digit sums then agree as integers. Reducing both equalities modulo \(q\) and using the field parabola proves the Sidon property. Along all composite \(n\to\infty\), the upper bound gives \(m/n\le1/p+2/\sqrt d\le1/2+2n^{-1/4}\). The examples \(n=2q\) attain density \(1/2\), so the limsup of the best integer-domain densities within this family is exactly \(1/2\).

In the balanced distinct-odd-prime range \(p\asymp q\) the exponent \(m=O(n^{3/4})\) is also attained up to constant factors. Take a power of two \(\ell\) with \(\tfrac12\sqrt{\min(p,q)}<\ell\le\sqrt{\min(p,q)}\). Label \(\ell^2\) vertices on one side by points of \(\mathbb F_\ell^2\), and \(\ell^2\) on the other by its nonvertical affine lines. Their \(\ell^3\) incidences contain no 4-cycle, since two distinct points cannot lie on two distinct lines. Embed the two vertex sets in the CRT coordinates of \(\mathbb Z/pq\). The modular parabola on the resulting domain is Sidon. At least half its inputs belong to one half of \([0,n-1]\), of width at most \(\lceil n/2\rceil-1\). On that half, congruent first-digit sums are equal as integers, so integer digit collisions would be modular parabola collisions. Thus at least \(\ell^3/2\gg n^{3/4}\) marks survive in \([1,n^2]\).

## What a different digit function must overcome

For an unrestricted digit map \(f:\mathbb Z/n\to\mathbb Z/n\), testing a full transversal \(a_i=i+nf(i)\) in the cyclic group \(\mathbb Z/n^2\) introduces an actual carry. If the transversal were Sidon, then for each nonzero \(D\bmod n\), its \(n\) ordered differences \(a_{i+D}-a_i\) would fill the \(n\) members of the residue class \(D\bmod n\). Their sum telescopes to zero modulo \(n^2\), whereas the sum of the required class is \(nD+n^2(n-1)/2\bmod n^2\). Comparing \(D=1,2\) contradicts this for \(n\ge3\). Partial cyclic transversals and ordinary integer Sidon sets with unrestricted digit maps are outside this argument.

The nearby cyclic product of orders \(k,k+1\) has a known positive Welch construction at \(k=p-1\). For an injective digit map whose every nonzero cyclic difference is injective, the circular Costas classification forces the larger cyclic order to be prime. These hypotheses are stronger than an arbitrary ordinary integer Sidon construction. The polynomial and transversal results above leave open sufficiently large unrestricted, coupled digit sets at composite sizes. [Rubio and Torres, *Circular Costas maps*](https://arxiv.org/abs/2210.16661)

The companion exact verifier compares the complete collision supports at seven semiprimes, finds the optimal cyclic fibres of four squares, realizes the cubic bounds at three prime cubes and checks every transversal at four twice-prime moduli. It also enumerates every subset at eight small composite integer digit moduli and checks the positive balanced and skew integer constructions.
