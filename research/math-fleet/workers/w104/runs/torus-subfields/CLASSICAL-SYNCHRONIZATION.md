# When the classical proper-subfield tests synchronize

Write $C_n$ for the explicitly classified classical unit exponents at even degree $n\ge12$, including their Frobenius rotations and the appropriate compositional inverses. This is an explicit arithmetic set defined whether or not the all-degree conjecture is true. At $n=2h$ for odd $h$ its orbit count is $2\varphi(h)+1$. At $n=4h$ for odd $h$ it consists of three orbits. The checked H2 file establishes the distinctness of the individual orbit families and the uniqueness of their normalized parameters. For odd half-degrees at least seven, Gold, reciprocal Gold, Kasami, reciprocal Kasami and inverse are disjoint categories. Two parameters in the same indexed category give the same orbit precisely up to sign modulo the field degree. The identity $K(-j)=2^{-2j}K(j)$ for the Kasami exponent explains the sign convention. [Checked H2 source and provenance](../official-reduction-steps/H2-provenance.json) · [Official check against the exact R1 parent](https://github.com/tharunekam/math-work/actions/runs/47494363324)

Say a unit $d$ passes a subfield test at degree $m$ if its reduction modulo $2^m-1$ belongs to $C_m$. The following two results classify **all units passing these arithmetic tests**. Whenever the proper fields have the conjectured classification, the results give necessary conditions for every four-uniform exponent in the ambient field.

## Odd half-degree

Let $n=2h$ with $h$ odd. Assume $h$ has at least two distinct prime factors and at least four prime factors counted with multiplicity. Test the maximal proper even degrees $2s_p$ with $s_p=h/p$ for primes $p\mid h$. Put

$$
H=\mathrm{lcm}_{p\mid h}(4^{h/p}-1)=\frac{4^h-1}{\Phi_h(4)}.
$$

A unit passes every test if and only if it agrees, modulo $H$, with some Frobenius rotation of an ambient classical exponent. Thus it is multiplicatively a classical power times a character of order dividing $\Phi_h(4)$. The conclusion concerns all proper even subfields. The odd subfield of degree $h$ is not one of the tests.

For two different primes $p,q\mid h$, the two tested fields share degree $2h/(pq)$ with odd half-degree at least nine. Gold, Kasami, their reciprocal categories and inverse all restrict to the same named categories in this common field. Indeed an even index $k$ with $\gcd(k,2s_p)=2$ remains an index with gcd two in every such divisor. Disjointness of the categories forces one common category for all restrictions. In the inverse case no parameter needs to be chosen.

In an indexed category choose for each $p$ the parameter $2j_p$, where $j_p$ is a unit modulo $s_p$ and sign is immaterial. On a pair of fields there is a unique sign $\epsilon_{pq}$ with $j_p=\epsilon_{pq}j_q$ modulo $h/(pq)$. Uniqueness follows because this common odd modulus exceeds two and the parameter is a unit. On any triple of distinct primes, reduce the three congruences modulo $h/(pqr)$. This modulus is odd and at least three because the prime factors of $h$ have total multiplicity at least four. Their product of signs must therefore be positive. For two vertices the same conclusion about consistent choices holds without any triangle. Choose a reference vertex and change signs to agree with it. The triangle condition makes every pair consistent. Generalized CRT then gives one $j$ modulo $\mathrm{lcm}_p(s_p)=h$. It is a unit because every prime of $h$ divides some $s_p$. The global parameter $2j$ therefore defines an ambient exponent in the common classical category.

For this global exponent $c$, the original unit $d$ is congruent on each field to $2^{t_p}c$. Since $c$ is a unit, reducing on common subfields forces the rotation indices $t_p$ to agree modulo the gcd of their field degrees. A second generalized CRT supplies a single rotation. The converse holds by actual restriction of each global classical power.

## An odd quarter-degree

Let $n=4h$ with $h$ odd, at least two distinct prime divisors, and at least three prime factors counted with multiplicity. Test all maximal proper degrees, namely $2h$ and $4s_p$ for $s_p=h/p$. Here $H=(2^n-1)/\Phi_n(2)$. Again, passing every test is equivalent to agreeing modulo $H$ with one global classical rotation. The global choices are inverse, Bracken–Leander and reciprocal Bracken–Leander.

Write $B_u=1+2^u+2^{2u}$. On degree $4v$ with $v\mid u$ and $u/v$ odd, $B_u$ restricts to $B_v$ or to $2^{2v}B_v$, according as $u/v$ is one or three modulo four. Reciprocal and inverse restrictions preserve their own categories. For distinct primes $p,q$ the common degree $4h/(pq)$ is at least twelve, where these three types are distinct. Hence all odd-prime maximal fields have the same type.

The intersection of degrees $2h$ and $4s_p$ has degree $2s_p$, where $s_p\ge9$. In the inverse case only the inverse class at degree $2h$ can restrict to inverse, by the previously proved binary-weight separation. In the direct Bracken–Leander case the common restriction has exponent $2+2^{s_p}$, a Gold rotation with parameter $s_p-1$. The degree-$2h$ class must be direct Gold; any index $k$ for it satisfies $k=\pm1$ modulo each $s_p$. The signs must agree since any two $s_p$ share the odd divisor $h/(pq)\ge3$. Therefore $k=\pm1$ modulo $h$, and its even parity makes it $h\pm1$ modulo $2h$. This is exactly the Gold restriction of $B_h$. Taking compositional inverses treats the reciprocal case. The rotation argument from the odd-half-degree proof completes the equivalence. [Binary-weight separation](CONNECTED-SUBFIELDS.md)

In both theorems the rotation period modulo $H$ is $n$, since the tested field degrees have lcm $n$. Distinct global classical orbits stay distinct modulo $H$. For the odd half-degree this follows by the same sign synchronization applied to two global parameters: the signs relating them at different vertices agree on their common odd divisor. For the odd quarter-degree the three types are already separated on an odd-prime maximal field. Reduction of units onto the units modulo $H$ is surjective with equal size fibers. Thus the exact number of **Frobenius orbits passing the subfield tests** is

$$
|C_n/\langle 2\rangle|\,\frac{\varphi(2^n-1)}{\varphi(H)}.
$$

## An obstruction for the product of three distinct primes

Let $h=pqr$ for three distinct odd primes at least seven. At each of the small modulus coordinates $p,q,r$, use the pair of half-positions $\{0,1\}$. At the two-factor coordinates $pq$ and $pr$, pair zero with zero and one with one. At $qr$, pair zero with one and one with zero, using CRT to form the two resulting integers. At a two-factor coordinate $u$ with positions $a,b$, take the actual local exponent $2^{2a}+2^{2b}$ modulo $2^{2u}-1$. Its index difference divided by two is a unit modulo $u$, so it is a standard Gold rotation. On every shared small field the actual reduced exponent is five. Generalized CRT produces a unit modulo the joint field-order modulus and it lifts to a unit modulo $2^{2h}-1$.

No single global classical rotation gives all these proper-even restrictions. Its category would have to be Gold. Its two bit positions would be even because they reduce to even positions in every tested field. Halving them gives two positions modulo $h$. The one congruent to zero at $p$ must be zero at both $q$ and $r$ by the first two pairings; the third pairing demands different residues at $q$ and $r$. This contradiction persists under global Frobenius rotation, which was already permitted by allowing arbitrary bit positions.

For $p,q,r=7,11,13$ the field degree is 2002. The local exponents are five in degrees 154 and 182, and $2^{132}+2^{156}$ in degree 286. All their proper-even subfield tests agree exactly. The construction disproves sufficiency of these subfield tests for recovering a global classical image at triple-prime half-degrees. The full differential uniformity of the resulting ambient unit is undetermined. [Explicit arithmetic checks](check-classical-synchronization.py)
