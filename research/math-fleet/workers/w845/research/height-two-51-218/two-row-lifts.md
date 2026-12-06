# Aperiodic two-row factorizations and a simultaneous nine-row deformation

Let \(F_i(X^i),F_j(X^j)\) be two normalized sign rows and \(L=\operatorname{lcm}(i,j)\). If \(B_i,B_j\) are arbitrary sign polynomials of lengths \(L/i,L/j\), then each \(B_w(X^w)U_w(X^L)\) is a signed row whenever \(U_w\) is. This follows from the unique quotient and remainder of a multiplicity modulo \(L/w\).

## Free phases with prescribed effective signs

For any integer \(b\ge2\) and sign \(\epsilon\), put \(P_{b,\epsilon}(z)=\sum_{r=0}^{b-1}\epsilon^r z^r\). Direct multiplication gives
\[
 P_{b,\epsilon}(z)P_{b,\epsilon}(-z)=R_b(z^2).
\]
For odd \(b\), \(R_b(t)=1+\cdots+t^{b-1}\). For even \(b\), the first half of its \(b\) coefficients are \(+1\) and the second half are \(-1\). Indeed the two geometric denominators multiply to \(1-z^2\), whereas their numerators multiply to \(1-z^{2b}\) in the odd case and \((1-z^b)^2\) in the even case.

Choose radices \(b_0,b_1,\ldots\) with place values \(d_0=1,\ d_{j+1}=b_jd_j\). Then
\[
 A(z)=\prod_j P_{b_j,\epsilon_j}(z^{d_j}),\qquad
 B(z)=\prod_j P_{b_j,\epsilon_j}(-z^{d_j})
\]
are signed series by unique mixed-radix representation. Their product is \(\prod_j R_{b_j}(z^{2d_j})\), independently of all the phases \(\epsilon_j\).

In particular prescribe any binary digit character \(g_n=\prod_{k\ge0}s_k^{\operatorname{bit}_k(n)}\). Group consecutive binary places into blocks terminating at the positions with \(s_k=-1\), using radix \(2^a\) for a block of length \(a\). The output on a block is negative exactly when its highest binary bit is one. If the negative positions end, the remaining quotient has constant target sign and can be expanded in radix three forever. This constructs \(A(z)B(z)=\sum_{n\ge0}g_n z^{2n}\), including the case of no negative positions. Each of \(A\) and \(B\) independently determines all phases by its coefficients at the place values, which are respectively \(\epsilon_j\) and \(-\epsilon_j\). Only countably many sign words are eventually periodic, so continuum many phase sequences make both rows aperiodic.

Every antiperiodic signed target admits the same multiplicity of lifts, even with an arbitrary initial sign block. Write \(G(t)=P(t)/(1+t^q)\) for a normalized length-\(q\) sign polynomial \(P\). Take any aperiodic pair \(A_0(u)B_0(u)=1/(1-u^2)\) from the constant-target construction. Then the two signed series
\[
 (1+z+\cdots+z^{2q-1})A_0(z^{2q}),\qquad
 (1-z)P(z^2)B_0(z^{2q})
\]
have product \(G(z^2)\). Both low blocks have length \(2q\), signed coefficients, and constant term one. Reading along the multiples of \(2q\) recovers the two aperiodic tails. Since any finite normalized sign word begins an antiperiodic word, any finite target prefix in a two-row doubling construction admits an all-order continuation with both raw rows aperiodic.

## Application to the height-two certificate

In the certified period-10,080 example the geometric signs at weights \(2,\ldots,9\) are \(+,+,-,+,-,+,-,-\). Partition these rows into \((2,4),(3,6),(5,8),(7,9)\), whose lcms are \(4,6,40,63\), respectively. For each pair, splitting both original geometric rows into length-\(L/w\) low blocks and tails at \(X^L\) gives one positive and one alternating geometric tail. Their product is \(1/(1-X^{2L})\). Apply the constant-target factorization to replace the two tails. The resulting product agrees coefficient for coefficient with the height-two certificate, while each of the eight higher rows is aperiodic. The four phase sequences may be chosen independently. Thus the bound of 218 nonternary positions in each period has realizations with all eight higher rows aperiodic. This deformation preserves the output and does not yield a ternary solution.

The accompanying verifier checks the finite block identities, mixed positive and negative binary digits, an antiperiodic eight-sign target, and the four nine-row substitutions. The formal identities establish the claims at all degrees.
