# Exact lifting at the odd prime 3

Let \(W_d(U)=\sum_{I\subseteq U}(d)^{\overline{|I|}}2^{\sum I}\). Prescribe both exponent supports through a finite height \(H\), where exponents are positive integers. Prescribe the final sizes \(c=|S|\), \(n=|T|\) and any signed integer \(D=\sum S-\sum T\). Assume each side has at least three places left above \(H\).

For every \(a\ge1\) there are completions with those sizes, the exact displacement \(D\), an adjacent pair in \(T\), and \(W_1(S)\equiv W_3(T)\pmod{3^a}\) **if and only if** \(c\not\equiv1\pmod3\). The completions may depend on \(a\). Prescribing a common minimum in the prefixes preserves it. If the prefixes already satisfy the moment equality modulo \(2^{H+1}\), every completion here keeps that congruence too.

Write \(\sigma=\sum_{i\in S}2^i\bmod3\). Only degrees zero, one and two remain in \(W_1\) modulo 3. Every squared weight is 1, giving
\[
 W_1(S)\equiv1+\sigma+\sigma^2-c,\qquad W_3(T)\equiv1.
\]
The values of \(\sigma(\sigma+1)\) exclude \(c\equiv1\). This is the previously used cardinality obstruction.

For the converse, choose one free ordinary exponent \(s\) even. After choosing every other ordinary parity except two, those last two choices can change \(\sigma\) to any residue. Set it to 0 for \(c\equiv0\), and to 1 for \(c\equiv2\). With \(S_0=S\setminus\{s\}\), the insertion coefficient \(2^sW_2(S_0)\) is a unit modulo 3, since \(W_2(S_0)\equiv1+2(\sigma-1)\). Choose two new adjacent exceptional exponents and use a third free exponent \(t\) to set \(\sum S-\sum T\equiv D\bmod2\). All new exponents can be distinct on each side and above \(H\). Make \(s,t\) the respective largest, outside the chosen adjacent pair. Increasing one of them by an even amount achieves exact displacement \(D\), preserving the parities and the unit.

Set \(T_0=T\setminus\{t\}\). Shifting both marked exponents by \(2j\), \(j\ge0\), preserves the prefixes, sizes, adjacency and \(D\). The subset-insertion formula changes the moment difference by
\[
 (4^j-1) C,\qquad C=2^s W_2(S_0)-3\cdot 2^t W_4(T_0).
\]
The original difference \(B\) is zero modulo 3 and \(C\) is a unit. Hence it suffices to realize \(4^j\equiv1-B/C\bmod3^a\).

More generally, for every odd \(M>1\), powers of \(1+M\) realize every principal unit \(1+M u\bmod M^a\). Indeed
\[
 (1+M)^{M^{r-1}}\equiv1+M^r\pmod{M^{r+1}}\quad(r\ge1).
\]
The binomial induction uses \(M\mid\binom M2\). Starting at \(j=0\), adding any digit \(mM^{r-1}\), \(0\le m<M\), permits any lift of the next base-\(M\) digit. Taking \(M=3\) finishes the proof.

## A simultaneous obstruction test at minimum exponent 14

For the cardinality pair \(c=1{,}759{,}365\), \(n=3{,}864{,}027\), every power of \(4095=3^2\cdot5\cdot7\cdot13\) admits a simultaneous congruence solution with the exact exponent displacement required by the leading terms. In this additional construction the specified low data are the common minimum 14 and an exceptional adjacent pair 14,15.

The outward factorial enclosures in the [checker](verify_odd_lifting.cjs) give binary exponents 33,962,667 for \(c!\) and 78,976,821 for \((n+2)!\). Multiplication by the normalized moment factor, strictly below \(2^{14}/(2^{14}-1)\), leaves both in their respective dyadic intervals. Thus equality would require \(D=45{,}014{,}153\), including the factor of two in \((n+2)!/2\).

Choose the following exponents modulo 12. Any repeated residue denotes distinct actual exponents above 15.

| Support | Fixed exponents | Additional exceptional residue | Remaining residue |
| --- | --- | --- | --- |
| Ordinary | 14 | One exponent equal to 8 modulo 12 | \(c-2\) equal to 0 modulo 12 |
| Exceptional | 14,15 | One exponent equal to 0 modulo 12 | \(n-3\) equal to 7 modulo 12 |

The exponent sums are 10 and 5 modulo 12. Choose an adjustable exponent on each side from its repeated residue class. They can be largest, so a multiple of 12 on one side realizes the precise \(D\). Since \(2^{12}=4096\), all stated weights modulo \(4095\) survive this adjustment. Both moments are 994 modulo 4095. The two marked insertion coefficients are 1562 and 2676 respectively, with difference 2981 modulo 4095, coprime to 4095.

The same simultaneous shift, now by \(12j\), adds \((4096^j-1)C\). Apply the odd-\(M\) digit argument with \(M=4095\). This gives solutions at any chosen precisions for the four primes together. This last seed establishes a cardinality and displacement result, whereas the pure 3-adic theorem above applies to every prescribed low prefix with enough free places.

Run `node verify_odd_lifting.cjs` to reproduce both seed computations, the directed binary exponent enclosures and 108 exact sample lifts. The [receipt](verification.json) records the output. The results concern congruences. An integer moment collision would require the same finite sets to satisfy equality.
