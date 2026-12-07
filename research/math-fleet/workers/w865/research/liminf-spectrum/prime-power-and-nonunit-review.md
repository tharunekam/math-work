# Odd nonunit discriminators and composite prime powers

Fix an integer \(c\) with \(|c|>1\). Write \(T_j=j(j-1)/2\) and \(x_j=2c^{T_j}\) for \(j\ge1\). A separating modulus gives distinct residues of \(x_1,\ldots,x_n\). The discriminator is the least positive separating modulus. Multiplication by 2 is invertible modulo every odd modulus considered here.

## Nonunit components

If \(n_j\to\infty\), the odd discriminators \(m_j\) share a prime factor with \(c\), and \(m_j/n_j\le C\) for fixed \(C\), then \(\liminf m_j/n_j\ge9\). This supplies the nonunit case of the threshold-8 test. The earlier W865 liminf proof also excludes nonunits using the finite divisors of the fixed base.

Write \(m=Bv\), where \(B\) contains the full prime powers in \(m\) supported on primes dividing \(c\). Thus \(B\ge3\) and \(\gcd(v,cB)=1\). If \(T_h\ge\log_2 B\), every \(x_i\) for \(i\ge h\) vanishes modulo \(B\). The remaining \(v\) possible residue classes give \(n\le h-1+v\). Taking \(h=2+\lceil\sqrt{2\log_2 m}\rceil\) and using \(m\ge n\to\infty\), we obtain \(1/C\le n/m\le o(1)+1/B\). Thus \(B\) stays bounded, and one fixed \(h\) suffices throughout the tail of the sequence. Eventually \(v>1\), and \(n\le h-1+\operatorname{ord}_v(c)\) shows that \(\lambda(v)\to\infty\), where \(\lambda\) is the exponent of the unit group.

If \(\lambda(v)\) is a power of two, so is \(d=\operatorname{ord}_v(c)\). The first \(d\) triangular residues modulo \(d\) are distinct. Indeed, a collision with \(1\le i<k\le d\) implies \(2d\mid(k-i)(k+i-1)\). Exactly one factor is even, and each is positive and strictly below \(2d\). For \(d\ge h\), the indices \(d,d+1\) collide modulo \(m\), since \(T_{d+1}-T_d=d\) and both terms vanish modulo \(B\). Therefore \(n\le d\), and the smaller modulus \(v\) separates the same prefix, contradicting leastness.

Otherwise write \(\lambda(v)=Ab\), with \(A\ge2\) a power of two and \(b\ge3\) odd. For any odd positive multiple \(u\) of \(b\), put
\[
i=(|2A-u|+1)/2,\qquad k=(2A+u+1)/2.
\]
The factors \(k-i,k+i-1\) are \(2A,u\) in some order, so \(\lambda(v)\mid T_k-T_i\). For \(u=b\), if \(i\ge h\), the pair also collides modulo \(m\) and
\[
n\le A+(b-1)/2\le Ab/3+1.
\]
The latter inequality follows from \((b-3)(A/3-1/2)\ge0\). If \(i<h\), then \(b=2A+O_h(1)\). Along that subsequence \(A,b\to\infty\). Take \(u=3b\). Now \(i\ge h\) and \(k=O_h(\sqrt{Ab})\), which is eventually at most \(Ab/3+1\). Thus in both cases \(m/n\ge Bv/(v/3+1)\) eventually, since \(\lambda(v)\le v\). The bounded integers \(B\ge3\) give the claimed liminf.

## Composite prime powers

For \(m=p^e\) odd, \(e\ge2\), any separating prefix has \(n=o(m)\) as \(p^e\to\infty\). If \(p\mid c\), take \(h\) with \(T_h\ge e\). Then \(x_h=x_{h+1}=0\bmod m\), giving \(n\le h=O(\sqrt e+1)\).

If \(p\nmid c\), put \(B=p^{\lfloor e/2\rfloor}\) and \(A=(p-1)p^{e-1-\lfloor e/2\rfloor}\), so \(AB=\varphi(p^e)\). Because \(B\) is odd, there is \(1\le i\le A\) with \(2A\mid 2i+B-1\). Set \(k=i+B\). Then \(2AB\mid(k-i)(k+i-1)\) and thus \(AB\mid T_k-T_i\). Euler's theorem gives a collision modulo \(m\) and \(n<A+B\). The estimates \(B\le\sqrt m\) and \(A\le p^{\lceil e/2\rceil}\le m^{2/3}\) hold for every \(e\ge2\).
