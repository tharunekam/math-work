# Every binary field degree for sixteen-bit nongeneric power cores

For every odd $3\le d\le65535$ other than the 22 Gold or Kasami exponents listed in the verification receipt, the monomial $x^d$ over $\mathbb F_{2^m}$ has a derivative fibre of size at least six whenever
$$
 2^{m/2}\ \ge\ 2(d-3)^2(d-5)+9.
$$
The bound $m\ge98$ is sufficient throughout the range. It applies to odd and even $m$ and includes all multiples of three outside the two named families.

Consequently, let a binary field contain the degree-$m$ subfield and let a power map restrict to exponent $2^h d\bmod(2^m-1)$ there. The same six witnesses in the subfield give a collision over the ambient field. In particular, for quadratic extensions this allows an arbitrary unit-circle residue, including a residue depending on $m$, and every relative rotation. When the ambient power is a permutation, the same conclusion follows if its compositional inverse has one of these restrictions, because differential uniformity is preserved by permutation inversion. The bound refers to the subfield degree $m$.

## Binary descent from one small simple fibre

Write $F_d(X)=(X+1)^d+X^d$, $o=\operatorname{ord}_d(2)$. Its zero fibre consists of the distinct $1/(\zeta+1)$ with $\zeta$ a nonidentity $d$th root of unity. It splits unramified over $\mathbb F_{2^o}$. Hensel lifting at zero shows that the constant degree of the arithmetic splitting field of $F_d(X)-Y$ divides $o$.

Each tabulated row gives three representatives of distinct translation-by-one pairs with a common output over $\mathbb F_{2^s}$. Their $F_d'$ values are nonzero. Hensel lifting the three representatives at their own common output embeds their generated function field in $\mathbb F_{2^s}((t))$ and in the ground splitting field. Its full constant degree divides both $s$ and $o$. Every row has $\gcd(s,o)=1$, so the selected triple curve is geometrically integral over the binary prime field.

After dividing $F_d(X_i)-F_d(X_1)$ by the two trivial linear factors for $i=2,3$, the two equations have degree $T=d-3$. The selected component has degree at most $T^2$, normalized genus at most $1+T^2(T-2)$, and at most $7T^2$ places on the exceptional hyperplanes at infinity or at a repeated pair. Hasse–Weil gives a point outside them at the displayed bound. The [complete-intersection and genus proof](../SPLIT-SPECIALIZATIONS.md) applies over every finite extension of the selected component's full constant field. The [earlier sixteen-bit certificate](../INTEGER-CORE-65535.md) gave descent to the four-element field for odd exponents coprime to three. The present certificates have binary descent and cover the additional odd exponents.

## Complete finite record

| Witness degree $s$ | Number of exponents |
|---:|---:|
| 3 | 4,194 |
| 5 | 2,463 |
| 7 | 5,488 |
| 9 | 2,951 |
| 11 | 12,482 |
| 13 | 4,470 |
| 15 | 76 |
| 17 | 591 |
| 19 | 30 |
| **Total** | **32,745** |

Field elements use binary polynomial-basis bit encoding, including the full monic field modulus. The last column records the multiplicative order of two modulo the ordinary integer exponent $d$. The segments split at multiples of 4,096 in $d$.

The generator searches pairs with logarithm tables. The independent verifier reads only the CSVs, verifies each field polynomial by the Rabin irreducibility criterion, checks each multiplicative order by modular powering and its prime divisors, recomputes all three derivative outputs by binary polynomial multiplication, checks the three formal derivatives using exponent $d-1$, and enforces exact coverage. Each row therefore checks six distinct inputs, since the derivative and its formal derivative are invariant under translation by one. Run the verifier with Node.js as shown below.

    node verify.js .
