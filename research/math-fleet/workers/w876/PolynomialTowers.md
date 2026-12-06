# Near-full polynomial rulers require an essentially prime modulus

Consider points \(x\mapsto(x,F_1(x),\ldots,F_s(x))\) in the additive group \((\mathbb Z/n\mathbb Z)^{s+1}\), where the \(F_i\) are integer polynomials of arbitrary degree. Let a Sidon subset of this graph contain \(\epsilon n\) points. Here Sidonicity means distinct unordered pairs, including equal summands, have distinct sums in the group. Define \(H=2/\epsilon\). If \(n>H^7\), then
\[
 n=p\,m,\qquad p\text{ prime},\qquad (p,m)=1,\qquad m<H.
\]
This restricts an attempted multiscale construction that preserves graph coordinates by reduction along a tower of integer moduli. It applies to a single graph polynomial or any finite collection at each modulus.

## Coprime factors

Suppose \(n=uv\) with \((u,v)=1\). Write the input as a cell of a \(u\)-by-\(v\) grid by the Chinese remainder theorem. Each polynomial is evaluated separately in the two rings. The two diagonals of a rectangle of distinct input cells have identical sums in every output coordinate. Thus the selected grid contains no rectangle. The double-count in CoordinateFingerprints.md gives, for its cardinality \(t=\epsilon uv\),
\[
 t\le v+u\sqrt v,\qquad t\le u+v\sqrt u.
\]
If \(u,v\ge H\), division by \(uv\) implies \(u,v\le H^2\). Hence \(n>H^4\) forces \(\min(u,v)<H\) for every coprime split.

Decompose \(n\) into its full prime-power factors. If one such factor \(Q\) is at least \(H\), its complementary factor is less than \(H\). Otherwise multiply factors until the product first reaches \(H\); the product is below \(H^2\). Since \(n>H^4\), the complement is also greater than \(H\), contradicting the preceding bound. Thus \(n=Qm\) with \(m<H\).

## Square factors

For any \(d^2\mid n\), put \(b=n/d\). On a fixed fiber \(x=a+bt\) with \(t\in\mathbb Z/d\mathbb Z\) one has
\[
 F(a+bt)\equiv F(a)+bt F'(a)\pmod n
\]
for every integer polynomial, since \(n\mid b^2\). The graph restricts to an affine map on the fiber. Therefore the selected \(t\)'s form a Sidon subset of \(\mathbb Z/d\mathbb Z\): a repeated pair sum modulo \(d\) would give a repeated graph sum. If a fiber has \(z\) selected values, its \(z(z-1)\) directed differences are distinct nonzero elements, so \(z\le1+\sqrt d\). Summing over the \(b\) fibers yields \(\epsilon d\le1+\sqrt d\), hence \(d\le H^2\).

If \(Q=p^e\) with \(e\ge2\), choose \(d=p^{\lfloor e/2\rfloor}\ge Q^{1/3}\). The square-factor bound would give \(Q\le H^6\), so \(n=Qm<H^7\). This proves the assertion.

## Ordinary integer coordinates and towers

For a graph with at most \(T\) different extra check tags, apply the result on the most frequent tag, of density at least \(\delta/T\) if the full density is \(\delta\). An injective *additive ordinary-integer encoding* of the least nonnegative graph representatives has a related bound. Partition each of the \(s+1\) coordinates into two intervals of length at most \(\lceil n/2\rceil\), and fix a simultaneous box and tag of density at least \(\epsilon=\delta/(2^{s+1}T)\). Inside a box, each ordinary coordinate pair sum ranges over an interval of width strictly smaller than \(n\). Equal modular pair sums in all coordinates therefore give equal ordinary coordinate sums and equal encoded sums. This proves modular Sidonicity on the chosen box and accounts explicitly for possible carries. An encoding nonlinear in the representatives need not preserve these sums.

In particular, suppose \(n_j\mid n_{j+1}\), and the resulting modular densities after any tag and box restrictions satisfy \(\epsilon_j\ge c/(\log n_j)^A\) for fixed \(c,A>0\). For large moduli, write \(n_j=p_j m_j\) as above. While \(p_j\) stays fixed, \(p_j\le n_j\ll p_j(\log n_j)^A\), allowing only \(O(\log\log n_j)\) dyadic scales. When the dominant prime changes, \(p_j\) divides \(m_{j+1}\), yielding
\[
 p_j< 2/\epsilon_{j+1}\ll(\log n_{j+1})^A,\qquad
 \log n_{j+1}\gg \frac{n_j^{1/A}}{\log n_j}.
\]
Thus such a nested polynomial-graph construction has large jumps between clusters of admissible modulus scales. The infinite Sidon problem also permits unrelated finite rulers and constructions outside polynomial graphs.

For \(n=p^{2k}\), the fiber argument alone gives at most \(p^k(1+p^{k/2})\) marks in any of these modular polynomial graphs. In particular a fixed-prime square-power tower already loses a power of the input size.
