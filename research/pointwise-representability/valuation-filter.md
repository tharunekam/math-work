# The fraction of second exponents restricted by the 3-adic valuation

Fix a positive integer \(n\equiv1\pmod3\). For \(K\ge0\), mark an exponent \(d\ge0\) if **both** differences
\[
n-25^d,\qquad n-4\cdot25^d
\]
have a 3-adic valuation in \(\{1,3,\ldots,2K+1\}\). Valuations here concern integers, including negative differences. A zero difference is unmarked. Marking is periodic in \(d\) with period \(3^{2K+1}\). The exact fraction of marked classes is
\[
\frac12-\frac1{6\cdot9^K}.
\]

For every marked \(d\), every Sun representation with second root \(2^c5^d\) and \(c\in\{0,1\}\) has first root \(2^a3^b\) with \(b\le K\). In particular this applies to both possible binary factors of the second root on the stratum \(n\equiv7\pmod8\). This gives a necessary test for each individual input. Marking a class does not establish that the remaining restricted pairs work for that input.

## Counting the residue classes

The order of 25 modulo \(3^j\) is \(3^{j-1}\) for \(j\ge1\). Indeed \(25-1=3\cdot8\). If \(u=1+3^jv\) with \(3\nmid v\), then the cube expansion gives \(v_3(u^3-1)=j+1\). Raising \(u\) to any positive exponent coprime to 3 preserves the valuation of \(u-1\), by the geometric-series identity. Thus \(25^d\) runs once through the subgroup of residues equal to 1 modulo 3 in each period. Multiplication by 4 permutes the same subgroup.

For either multiplier \(w=1,4\), the congruence \(w25^d\equiv n\pmod{3^j}\) occupies exactly one exponent class modulo \(3^{j-1}\). Within a common period its solutions with exact valuation \(j\) occupy fraction \(2/3^j\) whenever the period includes the next ternary digit. The congruences for the two multipliers modulo 9 are disjoint because their difference is \(3\cdot25^d\). One third of the exponents therefore give valuation exactly one for *both* differences. When one difference has an odd valuation \(j\ge3\), the other necessarily has valuation one. Adding those disjoint classes gives
\[
\frac13+4\sum_{i=1}^{K}3^{-(2i+1)}
=\frac12-\frac1{6\cdot9^K}.
\]
All of the tests use residues modulo at most \(3^{2K+2}\), yielding the stated period. At \(K=1\) exactly 13 of the 27 classes are marked for each possible input.

## Why a marked class bounds the first exponent

In a representation with \(b\ge K+1\), the first restricted square is divisible by \(3^{2K+2}\). Subtracting it from a difference of exact odd valuation at most \(2K+1\) leaves that odd valuation unchanged. A sum of two squares cannot have an odd 3-adic valuation. When 3 divides the sum it divides both coordinates, as follows by reducing squares modulo 3, and removing the common factor lowers the valuation by two. This contradiction proves \(b\le K\). The underlying valuation obstruction also appears in W105's earlier [3-adic descent](../math-fleet/workers/w105/threeadic/ThreeAdic.lean).

At \(K=1\), the count specializes to thirteen classes modulo 27. The argument above proves the bound for every \(K\).
