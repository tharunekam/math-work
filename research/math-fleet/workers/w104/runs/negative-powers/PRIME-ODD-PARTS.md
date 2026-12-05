# Maximal differential fibres for density-one prime odd parts

Fix \(L\ge2\), \(s=2^L\), \(E=s/2\). For an odd prime \(r>s+1\), put \(b=1+sr\), \(D=Er\), and \(e=\operatorname{ord}_r(s)\). The folded polynomial \(P_b(X^2+X)=X^b+(X+1)^b\) is **geometrically indecomposable**. If \(D>24\) and
\[
  r\,2^{(L-1)e}\ \ge\ D^{1+\log_2D},
\]
then its geometric group contains \(\operatorname{Alt}(D)\). For each fixed exponent satisfying these conditions, its differential uniformity over \(\mathbb F_{2^n}\) equals the algebraic maximum \(b-1\) for every sufficiently large even \(n\). The sufficient condition excludes at most \(O_L((\log X)^4)\) primes \(r\le X\), so these conclusions hold for density one among the primes.

## No intermediate block

The finite critical points of \(P_b\) have different exponent \(s\) and ramification index \(s\) or \(s+1\), as in [the critical-value proof](POSITIVE-INTEGER-CRITICAL-VALUES.md). An index \(s+1\) would require a nontrivial \(r\)-th root of unity in \(\mathbb F_s\). This is impossible since \(r>s-1\) is prime. Thus all finite critical points have index \(s\), different \(s\).

The [inertia at infinity](INTEGER-FULL-FIBRES.md) has \(r\) labels \(\mu_r\), each supporting the \(E\) folded tags \(\mathbb F_s/\mathbb F_2\). Over the algebraic closure, tame inertia cyclically permutes the labels and the wild elementary abelian subgroup acts by the evaluations of all \(\mathbb F_s\)-linear maps from \(\operatorname{span}_{\mathbb F_s}(\mu_r)\) to \(\mathbb F_s\), reduced modulo the translation by one. Distinct labels are linearly independent in pairs over \(\mathbb F_s\), since their ratio is a nonidentity \(r\)-th root and does not belong to \(\mathbb F_s\). Therefore any prescribed translation on a chosen label's folded tags can be carried out while fixing a second label pointwise.

If a proper block of the global geometric group meets two different label fibres, fix a tag of one fibre while translating the other fibre arbitrarily. Every such translate of the block intersects it and hence equals it. The block is consequently a union of whole label fibres. Its \(r\)-label cyclic translates partition the labels; for the regular cyclic action of prime degree the only blocks are singletons and the full set. Thus every nontrivial proper global block must lie within a single label fibre, and has size \(1<f\le E<s\).

Assume such a block exists. By Lüroth's theorem and the unique pole of a polynomial, the corresponding intermediate field gives a polynomial factorization \(P_b=J\circ V\) over the algebraic closure, with \(\deg V=f\). The polynomial \(V\) has no finite ramification. Indeed, at a ramified point of \(V\) the total ramification index must be \(s\). If \(J\) is unramified there, the inner index would be \(s>f\). If both ramify then both indices are powers of two and both different exponents are at least their respective indices. The tower bound gives total different at least \(e_V+e_V e_J=s+e_V>s\), also impossible.

At infinity the local inertia action of this inner extension is regular elementary abelian on its \(f\) sheets. To see this, intersect full geometric inertia with the stabilizer of the block. Its tame label permutation is trivial since the block lies in one label. The remaining group acts by translations on that entire label. The induced action on the block is transitive since \(V\) has a unique pole, hence is a regular translation group. The local extension for \(V\) of degree \(f\) is therefore already Galois.

Let \(T\) be the global geometric monodromy group of \(V\). Its splitting curve can only be branched at infinity. As the local normal closure there has degree \(f\), its different exponent equals the original different \(2f-2\), the latter by Riemann–Hurwitz for the polynomial \(V\). Applying Riemann–Hurwitz to the global splitting curve gives \(g=1-|T|/f\). Nonnegativity and transitivity force \(|T|=f\), so \(V\) is globally Galois. Its nontrivial deck group is the local elementary 2-group, acting by affine transformations of the projective line since infinity is the unique pole. A nonidentity affine involution in characteristic two is a translation. This would give \(P_b\) a nontrivial translation as well. The [binary submask calculation](POSITIVE-GAP-FOUR.md) rules this out since the binary weight of \(1+2^Lr\) is at least three. This proves geometric primitivity. The primitivity argument itself only used that \(r\) is prime and \(\gcd(r,s-1)=1\). The stronger numerical bound on \(r\) also handles the primitive group order exceptions below.

## The order of the primitive group

The folded wild rank is at least \((L-1)e\), by [the folded-rank lemma](INTEGER-DOUBLY-TRANSITIVE.md). The order-\(r\) cyclic tame element survives on the \(r\) labels. Hence the primitive group \(G\) has order at least \(r2^{(L-1)e}\). By [Attila Maróti, *On the orders of primitive groups*, Theorem 1.1](https://www.renyi.hu/~maroti/primitive.pdf), the displayed numerical hypothesis leaves either one of the Mathieu actions of degree at most 24 or a group containing an alternating product in its action on tuples of subsets. The degree in the latter case is \(\binom{u}{k}^{v}\). Since \(D=Er\) has \(r\)-adic valuation one, \(v=1\). Replacing \(k\) by its complement allows \(k\le u/2\). If \(k\ge2\), the divisibility \(r\mid\binom{u}{k}\) forces \(r\le u\), and \(\binom{u}{2}\le\binom{u}{k}=Er\le Eu\) gives \(u\le2E+1=s+1\), contrary to our prime bound. Thus \(k=1\) and \(G\) contains \(\operatorname{Alt}(D)\) in the natural action.

The [alternating lifting lemma](ALTERNATING-FULL-LIFTS.md) now bounds the constant degree of the entire unfolded splitting field by two. Every sufficiently large even-degree field has the whole fibre of size \(2D=b-1\).

## Counting the omitted primes

Write \(f_0=\operatorname{ord}_r(2)\). Since \(e=f_0/\gcd(f_0,L)\), failure of the size inequality implies
\[
 f_0 \le \frac{L}{L-1}(1+\log_2 D)\log_2 D.
\]
For \(r\le X\) this is \(O_L((\log X)^2)\). Each such prime divides \(\prod_{i\le Y}(2^i-1)\) with \(Y=O_L((\log X)^2)\), whose binary logarithm is \(O(Y^2)\). The number of distinct prime divisors is consequently \(O_L((\log X)^4)\), including the finite small-degree exceptions by enlarging the implied constant. This is a density statement for fixed \(L\) as the prime \(r\) grows. The field-degree threshold for the differential conclusions may depend on the chosen \(r\).
