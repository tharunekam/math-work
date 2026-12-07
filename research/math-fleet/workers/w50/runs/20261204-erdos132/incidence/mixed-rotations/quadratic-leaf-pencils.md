# Deficient-leaf field extensions at arbitrary conductor

Use the necessary least-norm comparison rules modulo \(H=\mu_\infty\langle h\rangle\) from global-dyadic-phase-bound.md. Let \(S\) be old sites of the normalized unit-edge component in \(K_M=\mathbf Q(\zeta_M)\), with \(30\mid M\), and let \(y\in S\) have exactly one unit neighbour in \(S\). Suppose \(y+T\) is a new unit-neighbour, so \(T\) is a root of unity. Then
* for at least four old sites, the order \(k\) of \(T\) modulo \(\mu_M\) is \(1,2,3\), or 4;
* for at least five old sites, \(k\) is 1 or 2;
* in the latter quadratic case every old site lies on the union of four generalized circles (Euclidean circles or lines) through the two foci \(y+T,y-T\).

For a nonzero off-unit offset \(p=y-a\) from a fixed old site, look at \(p+T\). Relative Mann grouping in \(K_M\) applies with the same subgroup \(\mu_M\) to the individual direction comparison and to the ratio between two such differences. The requisite equalities have at most four and six terms respectively and all primes at most six already divide \(M\). A dyadic scalar is \(h^j\) times one torsion factor, so it induces only a translate of the conjugate high support.

If \(k>2\), the only translated match between \(\{0,t\}\) and \(\{0,-t\}\) is the shift \(t\), giving \(|p|=1\), a contradiction. Every off-unit nonzero offset therefore furnishes an outside-\(H\) difference. Take two different offsets \(p,q\). Their common direction coset requires the product
\[
 1+p\bar q+\bar qT+pT^{-1}
\]
to be a scalar root twist of its conjugate. The support is \(\{-t,t\}\), with optional 0. If its shift is zero, coefficient comparison gives \(|p|=|q|\) and \((q-p)+pq\overline{(q-p)}=0\), hence both lengths one. A nonzero shift preserves the support only for an order-three full triple, or an order-four outer pair. With at least four old sites two offsets exist, proving the first claim.

At order three the nonzero shift cycles all three coefficient blocks and has unit modulus. Thus \(|p|=|q|=|1+p\bar q|=r\). Writing \(\psi\) for their angular separation gives \(2\cos\psi=1-r^2-r^{-2}<-1\), since \(r\ne1\). Three such offsets cannot exist: the squared norm of the sum of their unit directions would be strictly negative. At order four a nonzero shift on the two outer groups requires \(1+p\bar q=0\), uniquely determining \(q=-1/\bar p\). Here as well at most two offsets are possible. With at least five old sites a deficient leaf has at least three nonzero off-unit offsets. This proves the second claim.

At order two, \(K_M(T)\subseteq K_{2M}\) and its involution fixes \(K_M\) while sending \(T\) to \(-T\). For a doubled direction \(d\) in \(H\) in that field, its torsion factor also lies in \(\mu_{2M}\), whence the quotient of its two conjugates is \(1\) or \(-1\). For all differences yielding doubled directions in the one common outside coset, the same conjugate quotient equals a common phase up to sign. Set \(u=p/T\). The conjugate quotient of the doubled direction of \(p+T\) equals
\[
 C(u)=\frac{1-|u|^2+2i\operatorname{Im}u}{1-|u|^2-2i\operatorname{Im}u}.
\]
The points with \(u=\pm1\) could not have \(p\in K_M,T\notin K_M\). Thus \(C(u)\in\{1,-1,c,-c\}\) for every old site, for a single unit \(c\). Each fixed value amounts to one homogeneous real linear equation in \(1-|u|^2,2\operatorname{Im}u\). Its locus is a Euclidean circle or a line through \(u=\pm1\). Undoing normalization gives the stated coaxal pencil. The old site \(y\) itself belongs to the line.

For two field enlargements at distinct deficient leaves, every site fixed before both belongs to two such unions. Their pencil base pairs are different, since their midpoints are the distinct deficient vertices. The pencils share at most one member: two common distinct generalized circles would intersect in exactly their two distinct common finite base points, giving equal pairs. Without a common member their two four-member unions intersect in at most \(2\cdot4^2=32\) sites. With one common curve all sites off it are in at most \(3\cdot3\cdot2=18\) pair intersections. Thus a starting set with at least 33 sites and no line or circle containing all but 18 admits at most one further conductor enlargement along any sequence of deficient-leaf extensions; the only possible enlargement is the first quadratic two-layer. A former deficient vertex acquires its second neighbour at its first extension, so the later deficient vertices in this argument are distinct.

These statements concern subsets of the same normalized component to which the least-norm comparisons apply. They do not assume that every ambient site belongs to that component. The result is an ordinary structural proof, with no complete Lean grade.
