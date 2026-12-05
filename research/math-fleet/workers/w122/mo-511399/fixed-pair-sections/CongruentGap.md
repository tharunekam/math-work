# The half-difference must be a congruent number

If \(0<A<B\) and \((1+A^2)(1+AB)(1+B^2)\) is a square, then \(B-A=2k\) and \(k\) is the area of a rational right triangle. This restriction holds for every coefficient size and every difference. It excludes, for example, \(B-A=2s^2,4s^2,6s^2\) for every positive integer \(s\), using the classical noncongruence of 1, 2 and 3. The equivalence between rational triangle areas up to square rescaling follows by scaling all side lengths by \(s\). See [Keith Conrad, *The congruent number problem*, pp. 2–3](https://kconrad.math.uconn.edu/articles/congruentnumber.pdf).

## Explicit certificate

Opposite parities of \(A,B\) give odd 2-adic valuation to the symmetric product. Let \(Y>0\) be its square root, \(X=1+AB\), \(P=X^2+4k^2\), \(Q=4kX\), and \(S=X^2-4k^2\). The identity \(Y^2=XP\) follows from \((1+A^2)(1+B^2)=X^2+(B-A)^2\). Also \(X-2k=B(A-1)+A+1>0\). The three positive integers
\[
 U=S^2=P^2-Q^2,\qquad V=2PQ=8kY^2,\qquad W=P^2+Q^2
\]
are the sides of a right triangle. Their area is \(k(2YS)^2\), so division of every side by \(2YS\) gives rational area exactly \(k\).

The theorem `W122.CongruentGap.symmetric_gap_is_congruent` in `CongruentGap.lean` verifies the existence of all four positive integers, the Pythagorean equation, and the scaled-area equation. Lean 4.33.1 compiled the file and a second process imported the theorem. The reported axioms were `propext`, `Classical.choice`, and `Quot.sound`. The classical noncongruence applications and the elementary prime-power argument below are mathematical corollaries.

## Prime-power differences

Let \(t=\operatorname{sf}(X)\). It is odd. Both even coefficients give odd \(X\), and for both odd the two factors \(1+A^2\) and \(1+B^2\) have valuation one, forcing an even valuation in \(X\). Suppose an odd prime \(p\mid t\). Write \(s=v_p(X)\), which is odd, and \(e=v_p(k)\). If \(s<e\), the valuation of \(X(X^2+4k^2)\) is \(3s\); if \(s>e\), it is \(s+2e\). Hence \(s=e\), an odd positive number. With \(m=(A+B)/2\), we have \(X=m^2-k^2+1\), so \(m^2\equiv-1\pmod p\) forces \(p\equiv1\pmod4\). In particular,
\[
 t\mid\prod_{p\equiv1\pmod4,\;v_p(k)\text{ odd}}p.
\]

If \(k=p^e\) is a prime power and \(t=1\), write \(X=w^2\). Then \(X^2+4k^2=Z^2\) for an integer \(Z>X\), and \(Z,X\) have the same parity. The positive integers \((Z-X)/2,(Z+X)/2\) multiply to \(p^{2e}\) and differ by \(w^2\). Writing the smaller as \(p^i\) gives
\[
 w^2=p^i\bigl(p^{2(e-i)}-1\bigr),\qquad i<e.
\]
The second factor is prime to \(p\), so \(i\) is even and that factor is itself a square. This is impossible because it is one less than the square of an integer at least two. Therefore no symmetric pair has \(k=p^e\) with even \(e\), or with \(p=2\), or with \(p\equiv3\pmod4\), at any exponent.

In the remaining odd prime-power case \(e\) must be odd, \(p\equiv1\pmod4\), and \(X=p^e w^2\) with \(p\nmid w\). The equations then give \(w^4+4=pz^2\). Since \(k\) is odd, the two coefficients cannot both be even: one would be divisible by four and the other would equal two modulo four, making the original product five modulo eight. Both are odd. Thus \(w=2r\) is even and
\[
 (2r^2-2r+1)(2r^2+2r+1)=p(z/2)^2.
\]
The two factors are coprime positive odd integers, so one is square. If an integral common seed exists, the proof in `SymmetricGap.md` also gives \(16\mid X\). It follows that \(r\) is even and \(p\equiv1\pmod8\). These are necessary conditions for the remaining prime powers.
