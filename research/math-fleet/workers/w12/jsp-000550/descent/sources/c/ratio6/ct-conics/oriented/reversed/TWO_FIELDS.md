# Two auxiliary fields for the class-308 conic

Keep the degree-15 field \(K\), the coefficient \(A\), and the targets \(B,B'\) in the oriented norm certificate. The earlier element \(z_0\) satisfies \(N_{K(\sqrt A)/K}(z_0)=BB'\). This packet factors the radicand \(A\). It reduces the remaining construction to two explicit norm equations with common target \(B'\).

The data supply \(d_H,d_L,\tilde d_H,\tilde d_L,s,\tilde s\) and certify
\[
 A=s^2 d_Hd_L=\tilde s^2\tilde d_H\tilde d_L.
\]
For the dyadic primes \(H,L\) of ramification indices \(12,3\) and residue degree one, the fields have the following invariants. The tilde fields have the same invariants as their respective partners.

| Radicand | Absolute norm in \(K\) | Real signs | Discriminant valuations at \(H,L\) | Norm of relative discriminant |
|---|---:|---|---|---:|
| \(d_H\) | 1 | \(-,+,-\) | \(18,0\) | 262144 |
| \(d_L\) | \(-2\) | \(+,-,+\) | \(8,7\) | 32768 |

All four quadratic extensions are unramified at every odd place. For each radicand \(d\), the global Hilbert test verifies the local norm conditions for \(X^2-dY^2=B'\). The ideal \((B')\) is the product of two distinct degree-one primes, of norms 3 and 621077860407229.

If \(u_i^2-d_i v_i^2=B'\), then \(w_i=(u_i+\sqrt{B'})/v_i\) has norm \(d_i\) over \(K\). Each \(v_i\) is nonzero because \((B')\) has odd valuations. Write \(s w_Hw_L=a+b\sqrt{B'}\). This element has norm \(A\), and \(b\ne0\) because \(N_{K/\mathbf Q}(A)=-2\). The element \((a+\sqrt A)/b\) has norm \(B'\). Dividing \(z_0\) by it recovers an element of norm \(B\) and gives the original conic point.

The two factorizations are related by the unramified character \(\chi\). Both \(\tilde d_i/(\chi d_i)\) are explicit squares. The stored pair \(c_x,c_y\) satisfies \(c_x^2-\chi c_y^2=B'\), hence \((c_x+\sqrt{B'})/c_y\) has norm \(\chi\). With the supplied square scalings this lets a witness for either tilde radicand convert to its untwisted partner. This positive identity arose from principalizing two oriented ideals in the unramified quadratic field and correcting the degree-15 norm by units. The replay verifies the identity directly.

The maximum relative discriminant norm \(2^{18}\) is optimal among all factorizations of this fixed \(A\) into squareclasses. At \(H\), the character of \(K(\sqrt A)/K\) has conductor exponent 18 by the quadratic conductor–discriminant formula. A product of characters that are trivial on the same higher unit group is again trivial there. At least one factor therefore has conductor exponent at least 18. The valuation of its quadratic discriminant at \(H\) has the same exponent, and \(N(H)=2\). This bound concerns the fixed radicand in the stated construction. [J. S. Milne, *Class Field Theory*, conductor–discriminant formula](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## One class-specific principalization

The Magma input uses a reduced absolute generator \(v\) of \(K(\sqrt{d_L})\); its exact expression as \(v_x+v_y\sqrt{d_L}\) and its irreducible degree-30 polynomial are in absolute.gp. Of the primes above 3, the desired two have residue degree one, ramification index two, and satisfy
\[
 v_P(v-r)=1,\qquad v_P((v-r)^2-3)>2
\]
for \(r=0,1\), respectively. The two desired primes above 621077860407229 correspond to the simple roots 221284945804110 and 380376825845863. The GP replay identifies these four primes by extension from their specified degree-15 primes. The standalone input checks the norms of all four product ideals before requesting a generator.

A generator \(g\) of one product has \(N(g)/B'\) a unit. An exact unit or square correction giving \(N(g')=B'\) is still necessary. The conditional Magma class-group setting is used only for discovery. The recorded unconditional results comprise the factorizations, local conditions, unramified control and prime orientations. The two target coordinates, the class-308 conic point and the Cassels–Tate pairing remain open.

## Replay

From the parent oriented directory using PARI/GP 2.17.2, run the commands below and require empty stderr.

    sha256sum -c reversed/REVERSED_SHA256SUMS
    gp -fq -s 390M reversed/verify.gp > /tmp/c6-reversed.txt
    cmp /tmp/c6-reversed.txt reversed/receipt.txt
