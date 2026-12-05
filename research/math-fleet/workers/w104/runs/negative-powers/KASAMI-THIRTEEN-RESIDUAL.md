# A ramified-fibre certificate for the residual degree-six family

Let \(j\ge2\), \(b=(4^{2j+1}+1)/5\). The monomial \(X^b\) has differential uniformity at least six over every binary field of sufficiently large even degree. An explicit sufficient condition is
\[
 n=2m,\qquad 2^m\ge 2(b-3)^2(b-5)+9 .
\]
This excludes all non-Kasami terms of the sequence \(1,13,205,3277,\ldots\) independently of the exceptional-polynomial classification used to finish [the congruence-five proof](ALL-FIVE-MOD-EIGHT.md). It only needs this displayed form of \(b\). The statement identifying that sequence as all odd exponents whose derivative factors through the folded derivative for \(13\) is separate.

## A finite field on which every tag is a root

One of \(j,j+1\) has an odd prime divisor \(p\). Otherwise two positive powers of two would differ by one, forcing \(j=1\). The element \(5\) is invertible modulo \(4^p-1\) because \(p\) is odd and \(4\equiv-1\bmod5\). If \(p\mid j\), then \(5b\equiv5\bmod(4^p-1)\). If \(p\mid j+1\), then \(5b\equiv4^{-1}+1\equiv5\cdot4^{-1}\bmod(4^p-1)\). In either case \(X^b\) acts as a Frobenius power, namely the identity or the inverse of the fourth power, on \(\mathbb F_{4^p}\). Therefore
\[
 H_b(X)=X^b+(X+1)^b=1
\]
at every element of this field. For every \(z\in\mathbb F_{2^p}\), the two roots of \(X^2+X=z\) lie in \(\mathbb F_{4^p}\). Thus the polynomial \(P_b\) defined by \(H_b(X)=P_b(X^2+X)\) has **all \(2^p\) distinct half-field elements** in the single fibre \(P_b(z)=1\). Ramification can occur in this fibre.

## Counting points by averaging the local Frobenius coset

The map \(P_b\) is separable. At the value one its distinct geometric source points correspond to the inertia orbits on generic sheets. In the decomposition group above that value, choose a lift \(\tau\) of residue Frobenius for \(\mathbb F_{2^p}\). It maps each inertia orbit according to its source point. For each \(\tau\)-stable inertia orbit, summing the fixed-point counts of \(u\tau\) over inertia \(u\) and dividing by the inertia group order gives one: for each individual sheet in that orbit there are exactly its stabilizer order many successful choices of \(u\). Unstable orbits contribute zero. The average number of fixed generic tags consequently equals the number of distinct rational source points in the special fibre. Here it is at least \(2^p\). Some \(u\tau\) fixes at least \(2^p\) generic tags and in particular three distinct tags. The ordered triple's geometric monodromy orbit is stable under the \(p\)-th power of binary Frobenius.

The splitting constant degree for \(P_b\) divides \(\operatorname{ord}_b(2)\), by the unramified zero fibre of the full derivative, as in [the all-sheet lemma](INTEGER-FULL-FIBRES.md). Since \(b\mid 4^{2j+1}+1\), its order divides \(4(2j+1)\). Any odd prime \(p\mid j(j+1)\) is coprime to \(4(2j+1)\). The selected geometric triple orbit has period dividing both \(p\) and this constant bound, hence is defined over \(\mathbb F_2\). The [three-tag transfer](../singleton-fibres/SINGLETON-FIBRES.md) now gives the displayed six-input conclusion over the actual even-degree field. The effectivity comes from the residual curve genus bound at a generic triple; no unramified-input assumption is imposed at the source fibre of value one.
