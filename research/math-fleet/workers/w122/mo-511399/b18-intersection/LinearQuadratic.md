# Simultaneous linear and quadratic inputs at parameter 18

For the B18 family with coefficient triple \(8,b,518400b^3+38880b^2+969b+8\), consider the two additional abscissas
\[
 L=3600b+120,\qquad Q=518400b^2+23040b+276 .
\]
Their two-factor products \((bL+1)(cL+1)\) and \((bQ+1)(cQ+1)\) are squares in the polynomial construction. Simultaneous square values therefore require
\[
 u^2=28800b+961,\qquad v^2-2z^2=161,\qquad z=1440b+32,\qquad u^2=20z+321.
\]
Every integral solution with \(b\ge0\) reduces to one of **eight quartic Thue targets**. A height bound and an independently replayable congruence certificate prove that only the two base solutions occur. They have \(b=0,8\); neither gives three distinct positive coefficients.

## Reducing the generalized Pell equation

Take \(v>0\). Both real embeddings of \(v+z\sqrt2\) are positive. Multiplying by a suitable power of \((3+2\sqrt2)^2\) puts its size between \(\sqrt{161}/(3+2\sqrt2)\) and \(\sqrt{161}(3+2\sqrt2)\). Its reduced coefficient \(z_0\) then has \(|z_0|\le2\sqrt{161}<26\). Direct substitution in \(v_0^2=161+2z_0^2\) gives the eight pairs \((13,\pm2),(17,\pm8),(19,\pm10),(31,\pm20)\).

The recurrence for multiplication by \(17+12\sqrt2\) sends \((v,z)\) to \((17v+24z,12v+17z)\). Each of these eight seeds has period 24 modulo 1,440. Requiring \(z\equiv32\) leaves only the seed \((17,8)\) at exponent \(2\bmod24\), or \((31,-20)\) at exponent \(1\bmod24\). Thus every solution belongs to one of the two sequences
\[
 v+z\sqrt2=(V+Z\sqrt2)(3+2\sqrt2)^{48k},\quad k\in\mathbb Z,
\]
where \((V,Z)=(47,32)\) or \((16337,11552)\). In both cases \(321+20Z=u_0^2\), with \(u_0=31,481\), respectively. The [elementary verifier](b18-intersection-screen.cjs) checks every residue in all eight orbits. It also tests the square \(321+20z\) on both sequences for \(-10^6\le k\le10^6\). Using primes up to 1,800 leaves exactly \(k=0\) on each sequence. [Finite sieve results](b18-intersection-screen.json)

## Four targets per sequence

Write \((3+2\sqrt2)^{24k}=r+s\sqrt2\), so \(r^2-2s^2=1\). Set \(B_1=40V,\ C_1=40Z-642\). Then
\[
 u^2=u_0^2r^2+B_1rs+C_1s^2 .
\]
For \(s=0\) we have a base solution. Otherwise write \((u-u_0r)/s=p/q\) in lowest terms, \(q>0\), and put
\[
 A=p^2-C_1q^2,\qquad D=B_1q^2-2u_0pq .
\]
Expansion gives \(Dr=As\). The two binary forms \(A,D\) have no common projective root because \(B_1^2-4u_0^2 C_1=1{,}081{,}928\ne0\). Hence \(A,D\) are a common integral multiple of \(r,s\). With \(g=\gcd(A,D)>0\),
\[
 A^2-2D^2=g^2.
\]
Since \(\gcd(A,q)=1\), divisibility gives \(g\mid B_1q-2u_0p\) and then \(g\mid(B_1^2-4u_0^2 C_1)q^2\). The constant is \(8\cdot135241\), with 135241 prime. Both \(C_1\) are two modulo four. If \(p\) is odd then \(A\) is odd. If \(p\) is even then \(q\) is odd and \(A\equiv2\bmod4\). Therefore
\[
  g\in\{1,2,135241,270482\}.
\]

The two irreducible binary quartics \(F(p,q)=A^2-2D^2\) have monic univariate forms
\[
 F_1(x,1)=x^4-8964x^2+466240x-6661756,\qquad
 F_2(x,1)=x^4-2773764x^2+2514591040x-641147192956.
\]
Over \(\mathbb Q(\sqrt2)\) the quartic splits into \(A\pm\sqrt2 D\). The discriminant of either quadratic, divided by four, is \(40(2Z\pm\sqrt2 V)\). Its rational norm is \(1600(4Z^2-2V^2)=-515200\), so it cannot be a square in that field. Any root of a quadratic already generates a field containing \(\sqrt2\), since \(A/D=\pm\sqrt2\) and the two binary forms have no common root. This proves irreducibility over \(\mathbb Q\).

The [exact Thue driver](b18-intersection-thue.cjs) uses both quartics and all four positive targets \(g^2\) on each. For each returned primitive pair it checks the actual gcd, reconstructs the norm-one pair and the original \(v,z\), and verifies both original squares. The driver asks PARI for unconditional initialization and rejects errors or incomplete output.

~~~sh
node b18-intersection-screen.cjs
node b18-intersection-thue.cjs results
~~~

## Bounds forcing the indices to vanish

Let \(N=\max(|p|,q)\). Apply Theorem 3, equation (3.3), of Bugeaud and Győry to each of the eight irreducible Thue equations. Both coefficient heights are below \(H=10^{12}\), and every right-hand side is at most \(270482^2<B=10^{11}\). With \(n=4\), \(\log H<28\) and \(\log B<26\), the logarithmic bound is
\[
 \log N < 3^{39}4^{90}10^{72}28^7\,26 < 10^{157}.
\]
The last comparison uses integers. As \(|r|=|A|/g\le(1+|C_1|)N^2<10^6 N^2\) and \(2r=(3+2\sqrt2)^{24k}+(3+2\sqrt2)^{-24k}\), we obtain
\[
 24|k|\log(3+2\sqrt2) \le \log(2|r|)< 2\log N+15,
 \qquad |k|<10^{157}.
\]
[Published height bound, Acta Arithmetica 74 (1996), pp. 275–276](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7437.pdf#page=4)

For each seed a short certificate proves iteratively that \(M\mid k\). Begin with \(M=1\). A certificate row proposes the next prime factor \(f\). For each listed test prime \(\ell\), compute \((3+2\sqrt2)^{48M}\bmod\ell\) by repeated squaring. Starting at \(V+Z\sqrt2\), multiply by this step \(f\) times, checking the square condition \(321+20z\) in every residue class \(j\) of \(k/M\bmod f\). The verifier checks return to the starting pair, so checking these \(f\) classes covers every integer, including negative indices. In every row the only class surviving all its primes is zero. Thus \(fM\mid k\), and induction applies to the next row.

Each seed has 82 rows. They use 610 and 617 prime tests respectively and force the same 174-digit divisor \(M>10^{173}\). The direct verifier computes every exponent with arbitrary-precision integers and checks each proposed test prime and residue period independently of certificate discovery. Thus \(k=0\) in both sequences. The solutions with \(b\ge0\) are exactly **\(b=0\)** and **\(b=8\)**. They give a zero coefficient or a repeated coefficient, respectively. For every distinct positive triple in this B18 family the linear and quadratic additions are mutually exclusive.

[Index certificate](b18-index-certificate.json) · [Independent verifier](b18-index-verify.cjs)

~~~sh
node b18-index-verify.cjs
~~~

## Primitive rescalings of the coefficient triple

Take a positive scaling which sends the coefficients to \(A,k,(A/8)c\) and the original inputs \(36,45\) to \(288/A,360/A\). Integrality implies \(A\mid72\) and \(b=8k/A\), hence \(9b\in\mathbb Z\). The products of corresponding factors are unchanged by scaling. Even rational \(b\) in this range gives integral \(z=1440b+32\) and \(321+20z\), so a rational square root here is integral.

It suffices to repeat the seed test with \(z\equiv32\bmod160\). All eight seeds have period 24 under multiplication by \(17+12\sqrt2\). The earlier two surviving residues remain. The only additional ones are \((17,-8)\) at power \(6\bmod24\), and \((31,20)\) at power \(7\bmod24\). In either case \(z\equiv1\bmod3\) and \(321+20z\equiv2\bmod3\) throughout the progression. This excludes the two extra residues and proves the same linear–quadratic disjointness throughout these rescalings. [Rescaling verifier](b18-rescaling-verify.cjs)

Any rescaling retaining the further input \(40\) must also have \(A\mid320\), hence \(A\mid8\). It then has integral \(b\), so the separate integral disjointness results for input \(40\) apply directly.
