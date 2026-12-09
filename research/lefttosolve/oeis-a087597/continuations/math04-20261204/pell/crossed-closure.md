# A closure obstruction for crossed centered-root lifts

Fix positive integers \(u,v\) and signs \(s,t\in\{-1,1\}\). Given a pair of positive odd centered roots with \(x^2=8m+1\) and \(y^2=8D(m)+1\), set \(L=\mathrm{len}_{10}(m)\), \(q=10^L\), and
\[
 x'=4uqy+sx,\qquad y'=4vqx+ty,\qquad m'=((x')^2-1)/8.
\]
Here \(D\) writes the absolute differences of neighboring decimal digits, in their original order.

**Proposition.** No unbounded orbit of this fixed transformation satisfies \((y')^2=8D(m')+1\) at every step. The transformation may produce individual valid extensions. The proposition leaves the full infinitude question for A087597 open. It does not address lifts whose coefficients or rules change along the orbit.

### Size and the two seams

Write \(X=x^2,Y=y^2,Z=xy,d=D(m)\). Expansion gives
\[
 m'=2u^2Yq^2+suZq+m,\qquad d'=((y')^2-1)/8=2v^2Xq^2+tvZq+d,
\]
and \(Z'=16uvZq^2+4q(utY+vsX)+stZ\). Along a putative unbounded valid orbit, discard an initial segment. The inequalities \(q/10\le m<q\), \(1\le y\le x\), and \(x'\ge4uq-x\) imply that large \(q\) grow at least quadratically and stay large. All roots can be taken positive from this point. In fact, \(y'\le x'\) implies \((4uq+1)y\ge(4vq-1)x\). Thus \(y/x\) is bounded below away from zero, \(X,Y,Z\asymp q\), and \(q'\asymp q^3\) with constants depending on the fixed transformation.

For every \(L\ge2\), \(D(m)<0.9m\) when the first digit is 1, since its first output digit is at most 8. If the first input digit is at least 2, then \(D(m)<m/2\). Consequently \(y/x\) is uniformly bounded above by a number below 1 for large \(m\). Dividing the root updates yields \((y/x)(y'/x')=v/u+o(1)\). In particular \(v<u\).

The suffix of \(m'\) is the original \(L\)-digit word for \(m\). The digit immediately to its left is \(suZ\bmod10\). The corresponding output seam must have value zero, because \(d<q/10\) and \(d'\equiv d\pmod q\). Hence
\[
 \operatorname{firstdigit}(m)=suZ\bmod10.
\]
If \(A\) is the \(L\)-digit zero-padded expansion of \(suZ\bmod q\), the \(L-1\) *internal* differences of this middle block give
\[
 D_{L}(A)=tvZ\bmod 10^{L-1}.
\]
Both displayed identities apply to each old state whose successor is valid. A borrow from a negative middle term is already accounted for by the residue modulo \(q\).

### Which fixed coefficients could close?

Since \(Z'\equiv stZ\pmod{q}\), the first digit of \(m\) is constant at even-numbered steps. On the other hand,
\[
 x''=16uvq'q x+4u(tq'+sq)y+x.
\]
Using the size bounds above and \(m=(x^2-1)/8\), the logarithms satisfy
\[
 \log_{10}m''-\log_{10}m
 =2\log_{10}(16uv)+2(L+L')+O(1/q).
\]
The errors sum absolutely. If \(\log_{10}(16uv)\) were irrational, the even-step logarithms modulo 1 would be an irrational rotation plus a sequence tending to a constant. They would be dense, in conflict with the fixed first digit. If its logarithm is rational, the prime exponents of the integer \(16uv\) show that \(16uv=10^k\) for an integer \(k\ge4\).

The leading seam excludes \(10\mid u\). The inequalities \(v<u\) and \(uv=2^{k-4}5^k\) exclude \(u=1\) and a pure power of 2, since then \(u\le2^{k-4}<5^k\le v\). Therefore \(u=5^a\) with \(a\ge2\). For \(L\ge3\), the last two digits of the middle word form an odd multiple of 25, hence 25 or 75. Their difference is 3 or 2. The middle output seam implies \(5\nmid v\), which forces
\[
 u=5^k,\qquad v=2^{k-4}.
\]

If \(st=-1\), then \(Z'\equiv-Z\pmod q\). At the next step, the last \(L\) digits of the new middle block are the negative of the previous middle residue. For any two-digit suffix with nonzero units \(b\) and tens digit \(a\), negation turns those digits into \(10-b\) and \(9-a\). The units of the two difference words, \(|a-b|\) and \(|a-b+1|\), differ by one. The middle output residues would be \(tvZ\) and \(-tvZ\) modulo 10, whose difference is even. This excludes \(st=-1\), so the only remaining signs satisfy \(s=t\).

### A forced rational suffix limit

Throughout the remaining case \(Z'\equiv Z\pmod q\), so \(Z_n\) converges in \(\mathbb Z_{10}=\mathbb Z_2\times\mathbb Z_5\) to an element \(B\) with \(B\equiv Z_n\pmod{q_n}\). For a 10-adic digit sequence \(A=\sum_{j\ge0}a_j10^j\), let \(\partial A\) have digit \(|a_{j+1}-a_j|\) in position \(j\). Passing the middle identities to the limit, \(A=suB\) is odd with units digit 5 and satisfies
\[
 u\partial A=vA.
\]

There is at most one such sequence. Suppose \(a_0,\ldots,a_{n-1}\) are known for \(n\ge1\). The equation modulo \(5^{n+1}\) determines \(a_n\bmod5\) since \(v\) is a 5-adic unit and the first \(\max(0,n+1-k)\) digits of \(\partial A\) are already known. The equation modulo \(2^n\) determines the parity of \(|a_n-a_{n-1}|\), hence of \(a_n\), since \(u\) is odd and the first \(n\) digits of \(A\) are given. The two residues specify one decimal digit.

The same equation has a finite digit graph. Its initial state is \((5,0)\), and its transitions are
\[
 (a,c)\longrightarrow (b,(c+u|b-a|-va)/10)
\]
when the second entry is integral. The carry stays in \([-v,u]\), and an infinite path gives exactly the congruences defining the equation. Some state repeats on the unique path supplied by the orbit. Repeating the intervening cycle forever gives a path from the same initial state, so uniqueness forces eventual periodicity. Thus \(A\), and hence \(B\), is rational. As a rational element of \(\mathbb Z_{10}\), \(B\) has denominator coprime to 10. It is nonzero since \(A\) has units digit 5.

### The two squares contradict each other

For all sufficiently large \(n\), write
\[
 Z_n=B+C_n q_n,\qquad q_{n+1}=10^{h_n}q_n^3.
\]
Here \(C_n\) belongs to a finite set of positive rationals. Indeed its denominator divides the fixed denominator of \(B\), by the congruence \(Z_n\equiv B\pmod{q_n}\), and \(Z_n\asymp q_n\). The integers \(h_n\) range over a finite set by \(q_{n+1}\asymp q_n^3\). Set \(S_n= uY_n+vX_n\). Substitution in the update for \(Z'\) yields
\[
 (C_{n+1}10^{h_n}-16uvC_n)q_n^2
   =16uvBq_n+4sS_n+C_n.
\]
The right side is \(O(q_n)\). The coefficient on the left comes from a finite set and must eventually vanish. Hence \(S_n=-4suvBq_n-sC_n/4\).

Choose an infinite subsequence with constant \(C_n=C>0\). Then
\[
 (vX_n-uY_n)^2=f(q_n),\qquad
 f(Q)=(-4suvBQ-sC/4)^2-4uv(CQ+B)^2.
\]
The coefficient of \(Q\) is \(-6uvBC\ne0\). The leading coefficient is \(4uv(4uvB^2-C^2)\), and the constant is \((C^2-64uvB^2)/16\).

We use the [sparse-exponent square corollary of Siegel's theorem](sparse-exponents.md). A rational polynomial square at infinitely many powers of 10 has no nonzero root of odd multiplicity. If the quadratic coefficient vanishes, the constant is nonzero, leaving an inadmissible linear polynomial. If the quadratic coefficient is nonzero, the quadratic must have discriminant zero, since distinct roots would include a simple nonzero root. But its discriminant is \(uv(C^2-16uvB^2)^2\). Vanishing would make the leading coefficient \(-48u^2v^2B^2<0\), contradicting the nonnegative squares at unbounded \(q_n\). This proves the proposition.

The only Diophantine finiteness input is the sparse-exponent square corollary, whose proof and primary source are given in the linked note. No enumeration of seeds, coefficient ranges, or orbit lengths is required.
