# One more than a square in positive or negative repunit bases

For an integer \(a\) with \(|a|\ge2\), let \(R_\ell(a)=1+a+\cdots+a^{\ell-1}\). If \(k\ge1\) and \(R_\ell(a)=k^2+1\) for a positive length \(\ell\), then \(\ell=2\) and \(a=k^2\). Thus the quartic-plus-one moduli in the registered problem cannot come from a nontrivial repunit of length three or more, even if the repunit base is allowed to vary or be negative. This excludes, in particular, powers-of-three repunit constructions of base-3 pseudoprimes and the odd-exponent quotients \((A^\ell+1)/(A+1)\) for \(A\ge2\). The two-term identity by itself imposes no pseudoprime test.

The square-repunit equation is classical. Ljunggren's stronger classification for \((x^n-1)/(x-1)=y^2\), \(n>2\), also rules out the positive-base square case below since its two positive bases are 7 and 3. The argument here only needs Pell units with coefficients one away from a square. A published statement of the classification is Lemma 4 in https://math.colgate.edu/~integers/m34/m34.pdf . The case exclusions concern a construction family; the existence of a composite quartic-plus-one base-3 Fermat pseudoprime remains open.

## Positive bases

Length one gives 1. At length two the equality reads \(1+a=1+k^2\). For a positive base and \(\ell\ge3\), put \(n=\ell-1\ge2\). Then
\[
 k^2=a(1+a+\cdots+a^{n-1}),
 \qquad \gcd(a,1+a+\cdots+a^{n-1})=1.
\]
It follows that \(a=b^2\) and the second factor is \(c^2\), with \(b\ge2\). Multiplying by \(b^2-1\) gives a positive Pell solution
\[
 (b^n)^2-(b^2-1)c^2=1 .
\]

Put \(D=b^2-1\). The smallest unit \(u=x+y\sqrt D>1\) of norm \(1\) with integer coefficients is \(b+\sqrt D\): then \(y=(u-u^{-1})/(2\sqrt D)>0\), hence \(y\ge1\) and \(x^2=1+Dy^2\ge b^2\), with \(x>0\). All positive units greater than one of norm 1 are powers of this smallest unit, since multiplying by an appropriate integer power of its inverse leaves a unit in \([1,b+\sqrt D)\). Define \(T_j(b)\) to be the real (rational) coefficient of \((b+\sqrt{b^2-1})^j\). The required Pell solution would give \(T_j(b)=b^n\).

If \(j\) is even, binomial expansion gives \(T_j(b)\equiv(-1)^{j/2}\pmod b\). For odd \(j\) and each prime \(p\mid b\),
\[
 v_p(T_j(b))=v_p(b)+v_p(j).
\]
Indeed \(T_j(X)=\sum_{i\ {\rm even}}\binom ji X^{j-i}(X^2-1)^{i/2}\) for positive \(j\). For odd \(j\) its linear coefficient is \((-1)^{(j-1)/2}j\) and its other terms have degree at least three. This gives the valuation when \(p\nmid j\), including \(p=2\). For an odd prime \(p\) and \(p\mid x\), \(T_p(x)\) has valuation \(1+v_p(x)\). In the binomial formula all middle binomial coefficients are divisible by \(p\), the linear coefficient is \(\pm p\), and the unweighted \(x^p\) term has valuation strictly larger than \(1+v_p(x)\). The same is true of the remaining terms of degree at least three with coefficients divisible by \(p\). Finally \(T_{uv}(x)=T_u(T_v(x))\), directly by powering the norm-one units and their conjugates. Apply the prime step \(v_p(j)\) times after the part of \(j\) coprime to \(p\). This proves the formula.

Consequently \(T_j(b)=b^n\) would require \(b^{n-1}\mid j\). For \(j=1\) the equality is impossible since \(n\ge2\). For \(j\ge2\) the positive even terms in the binomial expansion give \(T_j(b)>b^j\), whence \(j<n\). But \(b^{n-1}\ge2^{n-1}\ge n\). This excludes the positive case at every longer length.

## Negative bases

Write \(a=-A\) with \(A\ge2\). Even lengths give a negative sum. For odd \(\ell\ge3\), \(n=\ell-1\) is even, and
\[
 k^2=A(A^n-1)/(A+1).
\]
The two integer factors \(A\) and \((A^n-1)/(A+1)\) are coprime, since \((A+1)\cdot(A^n-1)/(A+1)\equiv-1\pmod A\). Therefore \(A=b^2\), the second factor is \(c^2\), and \((b^n)^2-(b^2+1)c^2=1\).

Here \(D=b^2+1\), and the smallest positive integer-coefficient unit bigger than one of either norm \(1\) or \(-1\) is \(b+\sqrt D\), of norm \(-1\). For any such unit the conjugate has magnitude less than one, so \(x,y>0\) and \(x^2\ge D y^2-1\ge b^2\). The same descent into \([1,b+\sqrt D)\) gives all positive units as powers. A norm-one unit is an even power; its rational coefficient is congruent to \(D^{j/2}=1\bmod b\). The desired rational coefficient \(b^n\) is divisible by \(b\), an impossibility.

## Cyclotomic values at the Fermat base

If the index \(d=2^e p^f\) has just one distinct odd prime \(p\) and \(f\ge1\), elementary factorization gives
\[
 \Phi_d(A)=
 \begin{cases}
 R_p(A^{p^{f-1}}),& e=0,\\
 R_p(-A^{2^{e-1}p^{f-1}}),& e\ge1 .
 \end{cases}
\]
This follows from the quotient of the successive prime-power factors of \(A^d-1\), or by comparing primitive roots. Both bases have magnitude at least two when \(|A|\ge2\). Thus no such entire cyclotomic value is one plus a nonzero square.

At the registered base \(A=3\), the remaining indices with no odd prime divisors are also completely classified. For \(e\ge1\), \(\Phi_{2^e}(3)=3^{2^{e-1}}+1\). If this equals \(k^4+1\), then \(k=3^r\) with \(r\ge1\). The residue \(3^{4r}\) is \(-1\) modulo \(k^4+1>2\), so the order of 3 there is even; it cannot divide the odd exponent \(k^4\). Finally \(\Phi_1(3)=2\) is prime. Consequently a composite witness which itself is a single entire \(\Phi_d(3)\) must have an index \(d\) divisible by **two distinct odd primes**. Proper divisors of a cyclotomic value can have different arithmetic and are outside this exclusion.

Run `node verify.cjs` for 33,495 positive repunit values from bases of both signs, 21,360 exact Pell power tests and 9,120 prime-valuation comparisons. The integer argument above covers every length and base.
