# An unconditional dimension bound in the exceptional order

Let a dyadic collision profile of \(W_1=W_3\) have dimension \(r\), as in [VelocityDimension.md](VelocityDimension.md), and let \(n\) count its exceptional marks of **nonzero** velocity on that profile. The ordinary support, the two fixed bases, the directions of motion and their signs are arbitrary. Then
\[
 3r\le\begin{cases} n+7,&n\text{ even},\\ n+9,&n\text{ odd}.\end{cases}
\]
In particular, the dimension bound is independent of the ordinary cardinality and of the range ratio of the exceptional exponents. The result concerns a Laurent polynomial identity on a profile, not a lone numerical equality.

Write \(m\) for the number of moving ordinary marks. The preceding proof gives \(m\ge3r-2\). For a generic rational covector, let \(j,k\) count the exceptional and ordinary marks with positive pairing. At the top degree of the one-variable identity the coefficient relation is
\[
 k!W_{k+1}(C)2^U=((j+2)!/2)W_{j+3}(B)2^V.
\]
If \(j\) is even, any odd prime divisor of \(j+3\) precludes \(k\ge j+3\), because \(W_{j+3}(B)\) is one modulo that prime. If both \(j\) and \(n-j\) are even, apply this observation at the two ends. Then \(m\le n+4\), so \(3r\le n+6\). A covector can always be chosen to avoid the vanishing of any of the finitely many nonzero ordinary velocities as well as the exceptional velocities.

### Finding two even endpoint counts

Group the exceptional velocity vectors by their **unoriented** rational lines. Assume first that \(n\) is even.

* If a line contains an odd number of marks, take a covector on its perpendicular hyperplane away from all other exceptional lines' perpendicular hyperplanes. A small rational perturbation to either side changes the signs on precisely this class. Its two possible contributions to \(j\) have opposite parity. One of the neighboring generic covectors therefore has even \(j\), and then \(n-j\) is even. The perturbation may also avoid all ordinary walls. In rank one an odd class cannot occur here.
* If every line has even total multiplicity, its contribution to the parity of \(j\) is the same for either orientation. An even \(j\) already gives the previous result. Otherwise some line contributes odd parity. Restrict the entire profile to its annihilator, fixing \(k_0\ge2\) exceptional marks on that line. All other lines have their original positive-count parity under any generic covector on the annihilator: that parity did not depend on orientation. Thus the reduced profile has even positive and negative exceptional counts. Zero-velocity ordinary and exceptional marks become part of their respective fixed bases, with their distinct positive offsets unchanged. The reduced rank is \(r-1\), since the exceptional vectors span the original velocity space and precisely one line has been quotiented out. Applying the earlier inequality in the reduced profile gives \(3(r-1)\le n-k_0+6\), or \(3r\le n+7\). If no dimensions remain, the bound holds immediately.

For odd \(n\) there is at least one odd-multiplicity line. Restricting to its annihilator freezes exactly its class, at least one exceptional mark, leaving an even order \(n'\le n-1\) and rank \(r-1\). The even result gives \(3(r-1)\le n'+7\), hence \(3r\le n+9\). An identity on any such rational subspace follows by clearing denominators in a basis and substituting Laurent monomials; this does not assume the substituted exponents stay positive at every parameter. Only their offsets at the actual reference point must be positive.

### Consequence for growing remote supports

Fix a low exceptional base \(B\), an integer \(K\ge2\), and \(s\) further exceptional positions in \([H,KH]\). The ordinary support is unrestricted. Bounding the whole exceptional moment as in the preceding paper shows that there are at most \(Ks\) high ordinary marks for \(H\) sufficiently large relative to \(O_B(s\log(s+2))\). Each full valuation-merger profile costs at most \(\exp(O_{B,K}(s2^{Ks}))\) possibilities and has at most \(s\) moving exceptional marks. Its dimension is at most \(\lfloor(s+9)/3\rfloor\). Among all such high supports the proportion admitting numerical equality is at most
\[
 H^{-s+\min(s,\lfloor(s+9)/3\rfloor)}
 \exp(O_{B,K}(s2^{Ks}+s\log(s+2))).
\]
To obtain the bound, fix the uniquely determined low ordinary prefix and the integer merger profile, then fix a set of free integer coordinates in its affine space. This costs \(O_K(H)^{\dim}\) tuples per profile, while \(\binom{(K-1)H+1}{s}\ge(H/s)^s\). With a designated adjacent high pair, replace the ambient dimension \(s\) by \(s-1\) in both occurrences outside the floor. If \(s\le(1/K-\epsilon)\log_2\log H\), the exponential factor is \(H^{o(1)}\), uniformly. In particular the loss in degrees of freedom grows as \(2s/3-O(1)\), also for non-dyadic fixed \(K\).

The rank theorem uses no asymptotic or numerical input. The accompanying exact replay constructs the required generic covector and restrictions on 4,016 signed configurations, including 531 odd-class wall crossings and 982 even-class restrictions. The lower-rank and endpoint premises are proved in [VelocityDimension.md](VelocityDimension.md). [Verifier](verify-even-endpoints.cjs) · [Replay](even-endpoints-check.json)
