# Four binary digits of the exceptional velocity profile

This is a necessary condition on one-dimensional families in @kamijyojapan's adjacent-support problem. It holds for every number of marks and every collection of positive velocities. Earlier work on the underlying moment problem is due to @RoaringRagnar, @YizhiJiao and @jknollm. The two registered residual cases remain open.

Write an ordinary moving mark as \(2^e Z^s\), with positive integral velocity \(s\). Fixed marks have \(s=0\) and positive \(e\). On each side, marks of the same velocity have distinct integral exponents. Let \(A\) and \(B\) denote the sums of the individual ordinary and exceptional marks. If \(W_1(A)=W_3(B)\) as polynomials, their minimum ratios \(e/s\) among moving marks agree: take the minimum on the union and apply the one-bit comparison below at a speed attaining it. Choose any nonnegative rational \(\rho\) at most that common minimum, and put \(F(g)=\lceil\rho g\rceil\). A common integral translation of the parameter can be used first when necessary.

Use the basis \(X_g=2^{F(g)}Z^g\). In this basis \(X_iX_j=2^{F(i)+F(j)-F(i+j)}X_{i+j}\), with an integral nonnegative exponent. All marks have integral coefficients in this algebra. The coefficient of \(X_g\) in \(A\) or \(B\) is precisely the binary mask of that velocity after subtracting \(F(g)\) from the offsets. Let \(E_k(A)\) be the \(k\)-th elementary symmetric function of the individual marks, and \(P_k=E_k(A)\bmod 2\). Products of \(P_k\)'s in the formulas below use the multiplication rule above modulo two.

For all \(g\) simultaneously the exceptional masks obey
\[
 3B\equiv A+6E_2(A)+10E_3(A)
       +8(P_1+P_2+P_3)(P_1+P_2)\pmod {16}.
\]
Multiplication by 11 modulo 16 therefore determines all four exceptional digits from the ordinary side. The three-digit version is \(3B\equiv A-2E_2(A)+2E_3(A)\pmod8\).

To prove the formula use \(W_d=\sum_k(d)_k E_k\), where \((d)_k\) is a rising factorial. Modulo two the two zeroth-bit masks agree at every speed, so \(E_k(B)\equiv E_k(A)\pmod2\); equal-speed marks of positive residual disappear here. Modulo four,
\[
 3B\equiv A+2E_2(A)+2E_3(A).
\]
Thus the XOR of the second bits of \(A,B\) is \(T=P_1+P_2+P_3\). Changing the second-bit marks gives
\(E_k(B)-E_k(A)\equiv2T P_{k-1}\pmod4\): choosing two such changes costs a factor of four, and the other \(k-1\) marks must be from the common zeroth-bit set. This argument allows a zeroth-bit and second-bit mark at the same speed, which are two distinct marks. The residues of the coefficients for \(k=1,\ldots,5\) modulo 16 are \(1,2,6,8,8\) for the ordinary side and \(3,12,12,8,8\) for the exceptional side. Larger orders vanish. The fourth and fifth elementary polynomials therefore cancel modulo 16. Substituting the second-bit changes with \(k=2,3\) proves the stated result.

### Two required higher velocities

Suppose the three largest **distinct ordinary velocities** are \(a>b>c>0\), and that each carries a mark of exponent exactly \(\rho a,\rho b,\rho c\), respectively. Other ordinary marks and all fixed marks are unrestricted. Then the exceptional side must contain a mark at each of the following two velocities and exponents:
\[
 (a+b+c,\ \rho(a+b+c)+1),\qquad
 (2a+2b+c,\ \rho(2a+2b+c)+3).
\]
At the first velocity the zeroth bit is absent, and at the second the previous three bits are absent.

For the first assertion the largest term of \(P_3\) has degree \(a+b+c\) and occurs once. It incurs no ceiling carry. Each of \(P_1,P_2\) has smaller degree. For the second put \(g=2a+2b+c\). The unique highest term in \(P_2P_3\) has degree \(g\) and incurs no carry. All of \(P_1^2,P_2^2,P_1P_3\) have smaller degree. The terms \(A,E_2(A)\) cannot reach \(g\). A triple with degree above \(2a+b\) can only use three marks of speed \(a\). They have distinct offsets of total at least \(3\rho a+3\). Even in the possible coincidence \(3a=g\), their product times 10 vanishes modulo 16 after normalization. Hence \(3[X_g]B\equiv8\pmod{16}\), proving the assertion.

### Replay

The [standalone verifier](verify-four-bit-transform.cjs) reconstructs the exceptional mask from the original insertion recursion \(W_d(S+w)=W_d(S)+dwW_{d+1}(S)\), independently of the displayed four-bit formula. For each degree it inserts actual bits until the order-three coefficient equals the order-one target. At every bit the multiplier of the new power of two is odd. This gives a unique truncated completion, even for ordinary data with no exact polynomial partner. Small examples also compare the order-one polynomial against a direct sum over all its subsets using unnormalized integer powers of two. The [recorded replay](four-bit-transform-check.json) covers 32,889 coefficients from 800 inputs and 300 examples of the two forced velocities.
