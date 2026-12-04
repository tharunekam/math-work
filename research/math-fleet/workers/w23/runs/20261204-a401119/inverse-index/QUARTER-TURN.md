# A local circle quarter-turn forces eight inputs, in every half-degree

**Ordinary proof, not yet a kernel receipt.** Let q=2^m, K=GF(q),
L=GF(q²), M=q+1. Let d>0 be a unit modulo q²−1 and satisfy
d≡−1 mod q−1. If gcd(d²+1,M)>1, then δ_L(x^d)≥8.
Equivalently the residue s=−d mod M must avoid every square root
of −1 at every prime of M for differential uniformity at most four.
Only a *single* prime of agreement is needed, with no choice of
square root made on other factors and no parity condition on m.

Choose a prime ℓ dividing both d²+1 and M and a primitive ℓ-th root
v in L. Because ℓ is odd, v^q=v⁻¹≠v. Put U=1/(1+v), so U^q=U+1
and U^(q−1)=v. Its multiplicative order divides (q−1)ℓ. Modulo q−1,
d²≡q≡1; modulo ℓ, d²≡q≡−1. Since gcd(q−1,ℓ)=1,

    U^(d²)=U^q=U+1.

Write f(x)=x^d, p=f(U)+f(U+1). This is nonzero by injectivity,
and is in K because Frobenius swaps U and U+1. Let V=f(U)/p.
Since f(cz)=c⁻¹f(z) for c∈K*, one has

    V^q=V+1,    f(U)=pV,    f(V)=p(U+1),
    f(U+1)=p(V+1),           f(V+1)=pU.

The last identity follows by q-conjugation. The four directions
U,U+1,V,V+1 are different: V=U would imply pU=p(U+1), and if
V=U+1 then f(U+1) is both pU and p(U+1). Thus k=U+V belongs
to K\{0,1}. There are now four distinct direction edges

    {U,V}, {U+1,V+1}, {U,V+1}, {U+1,V}.

For an edge {a,c} use the normalized input pair
{a/(a+c),c/(a+c)}. Its increment is one, and its derivative is
(a+c)(f(a)+f(c)) since a+c is nonzero and in K. The first two
edges give k·p(k+1); the other two give (k+1)·pk. All four
unordered input pairs are disjoint: each original direction a has
relative trace 1, so from either input x one recovers a+c as
1/(x+x^q), and then recovers both original endpoints. The four
edges were distinct. This gives eight actual inputs at the same
base-field output pk(k+1).

## Consequence for all projective two-cycles

Consider the permutation of circle elements modulo inversion,
w∼w⁻¹, induced by w↦w^s. A nonfixed class of length two means
s²≡1 or −1 modulo ord(w), but s≠±1 modulo ord(w).
For s²≡−1, any prime factor of the order gives the eight-input
obstruction above. For s²≡1, the odd, coprime-to-each-other factors
gcd(s−1,ord(w)) and gcd(s+1,ord(w)) multiply to ord(w);
both exceed one. The independent unconditional mixed-sign theorem
in blob 8fc2eef75ad2d9e9691835ee8ded6e57e48f145b supplies six
inputs. Hence on *every* half-degree an admissible normalized
circle permutation has no cycles of length exactly two, even if it
has arbitrary longer cycles elsewhere. This strengthens the global
involution conclusion; it does not exclude the longer cycles.

For instance if m≡2 mod4 then 5|M, and the two residues ±2 mod5
are excluded at once: half of all normalized unit exponents, with
no restrictions modulo the remaining factors. More generally for
every ℓ|M with ℓ≡1 mod4, two of the ℓ−1 possible slopes at ℓ
are excluded, independently by the Chinese remainder theorem.
