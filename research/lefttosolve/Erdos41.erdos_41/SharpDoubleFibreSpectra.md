# Congruent pairs in ordinary B₃ rows: exact endpoint and every attainable double spectrum

Let \(A\subseteq\mathbb Z\) be an ordinary \(B_3\) row of finite diameter \(X\), \(M\) a positive integer, and \(s_r=|A\cap(r+M\mathbb Z)|\). Write \(L=\lfloor X/M\rfloor\). Then
\[
 \sum_r\left\lfloor s_r^2/4\right\rfloor\le\lceil L/2\rceil,\qquad
 \sum_{r:s_r\ge2}s_r\le 2\lceil L/2\rceil.
\]

Split each sorted residue fibre into a lower part and an upper part of sizes \(\lfloor s_r/2\rfloor,\lceil s_r/2\rceil\). Use every oriented edge from its lower part to its upper part, and divide its positive gap by \(M\). All quotient labels are different by the Sidon property of \(A\). Their union \(D\subseteq[1,L]\) is sum-free: a relation between two positive labels summing to a third would give a three-term equality of original vertices with two globally upper vertices on one side and just one on the other. These vertex multisets differ. The argument permits repetition of a label. For any nonempty positive sum-free \(D\) with maximum \(q\), the sets \(D\) and \(q-D\) are disjoint in \([0,q]\), hence \(|D|\le\lfloor(q+1)/2\rfloor\le\lceil L/2\rceil\). This proves the first estimate. Each \(s\ge2\) satisfies \(s\le2\lfloor s^2/4\rfloor\), proving the second.

If the nonsingleton-vertex count attains the second bound and is positive, every nonsingleton fibre has exactly two members and their quotient-gap set is sum-free of maximum possible size. If \(L\) is odd, it includes \(L\) and contains exactly one of each complementary pair \(j,L-j\) for \(0\le j\le L\).

## The converse with optimal physical scaling

For every nonempty finite sum-free \(D\subseteq[1,L]\) and every sufficiently large prescribed integer \(M\ge C L^2\), there is an ordinary \(B_3\) row with exactly \(|D|\) residue fibres modulo \(M\), each of size two, whose positive quotient gaps are precisely \(D\). Its actual diameter is exactly \(M\max D\). The implicit absolute constant is independent of the factorization of \(M\).

Choose a prime \(p>\max(3L,3)\) with \(p\ll L+1\). Use parameters \(y\in D\cup(-D)\) as ordinary signed integers. Their residues form a symmetric sum-free subset of \(\mathbb F_p\): a three-term congruence \(a+b=c\) has discrepancy smaller than \(p\) and reduces, upon sorting signs, to a forbidden positive sum in \(D\). Take an integer base \(B=4p\) and \(F(y)=[y^4]_p+B[y^2]_p\), with least residues. Define \(e(y)\in\{0,1\}\) by \(e(y)=M(L+y)\bmod 2\), and use the integer sites
\[
 a(y)=\{M(L+y)+4F(y)+e(y)\}/2 .
\]
Take \(M>3(4(B+1)p+1)\), which is allowed by the stated absolute bound. In an equality of triples multiply by two and divide by \(M\). The lower strings have total \(<M\), so the equality recovers the actual sum of the three \(y\)'s. Divide the lower equality by four: the three parity corrections sum to at most three, proving equality of the \(F\)-sums. Then divide by \(B\) to recover separately the sums of square and fourth-power digits. The theorem *SymmetricQuarticChart.unique_iff*, at commit 60357c2f940bb6b22c8cba37543c6d720101c23e, identifies the field parameter multisets; distinct signed parameters remain distinct modulo \(p\). Hence the actual row is ordinary \(B_3\).

Opposite parameters have the same \(F\) and the same parity correction, so \(a(d)-a(-d)=Md\). For \(d\ne d'\) in \(D\) the squares are different modulo \(p\). The corresponding lower strings \(4F+e\) are distinct and \(<M\). If two sites at these different absolute parameters were congruent modulo \(M\), their doubled sites would be congruent too, contradicting these distinct lower strings. The site labels increase with signed \(y\), since the top term increases by at least \(M\) while the lower strings differ by less than \(M\). The two extreme sites are therefore the opposite pair belonging to \(\max D\), proving the diameter claim.

In particular the exact bound for nonsingleton vertices is attained whenever \(D\) is a maximum sum-free subset of \([1,L]\) containing \(L\). The upper interval \(\{\lfloor L/2\rfloor+1,\ldots,L\}\) works for every \(L\). For \(|D|\asymp L\) and \(M\asymp L^2\) the diameter is comparable to the cube of the number of sites. The earlier *SharpModularOldGapCapacity.md* realizes every sum-free spectrum without controlling the ambient row diameter. This construction gives the exact physical diameter, the complete residue-fibre pattern, and a critical-size integer row.
