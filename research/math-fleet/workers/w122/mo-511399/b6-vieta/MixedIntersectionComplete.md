# Intersection of the two infinite B6 fourth-input constructions

For \(c=576b^3+432b^2+105b+8\), the triple \((8,b,c)\) has three generic positive inputs \(3,6,72b^2+54b+13\). Its linear and quadratic additional inputs can both occur at a nonnegative integer \(b\) only when **\(b=0\)**.

For the two polynomial candidates the other two factors already have square product. Hence both require
\[
 x^2=192b+81,\qquad y^2=4608b^2+1920b+225 .
\]
Reduction of the second equation modulo five forces \(5\mid b\) and \(5\mid y\). Set \(v=48b/5+2,\ u=y/5>0\). Then \(u^2-2v^2=1,\ x^2=20v+41\). Since \(b\ge0\), \(u+v\sqrt2=(3+2\sqrt2)^n\) for a positive integer \(n\). This is the standard Pell parametrization, also obtained by multiplying by \(3-2\sqrt2\) until the unit lies in \([1,3+2\sqrt2)\), where its only nonnegative integral pair is \((1,0)\). Modulo 48 the recurrence has period eight and the second coordinate is \(0,2,12,22,24,26,36,46\) on residues \(0,\ldots,7\), respectively. Consequently \(n=1+8k\) for \(k\ge0\).

Write \((1+\sqrt2)^n=a+d\sqrt2\). Then \(a^2-2d^2=-1,\ v=2ad\), giving \(x^2=-41a^2+40ad+82d^2\). The case \(a=d\) has \(a=d=1\), \(n=1\), \(b=0\). Otherwise set \(p/q=(x-9d)/(a-d)\) in lowest terms with \(q>0\). Expansion and cancellation of \(a-d\) give \(Ba=Ad\), where
\[
 A=p^2-18pq-q^2,\qquad B=p^2+41q^2.
\]
Since \((a,d)=1\), \((A,B)=\pm g(a,d)\), \(g=\gcd(A,B)\). Also \(\gcd(B,q)=1\), so \(g\mid18p+42q\) and \(g\mid42^2+41\cdot18^2=15048\). This yields the quartic Thue equation
\[
 2B^2-A^2=p^4+36p^3q-158p^2q^2-36pq^3+3361q^4=g^2.
\]
The quadratic factors \(A\pm\sqrt2B\) have discriminants divided by four equal to \(\mp40\sqrt2\), of negative norm. Neither can split over \(\mathbb Q(\sqrt2)\). The common-root resultant above is nonzero, so any root determines \(\sqrt2=\pm A/B\). Thus the quartic is irreducible.

Take \(H=10^4,\ B_0=10^9>15048^2\). Bugeaud and Győry, Theorem 3 (3.3), gives for \(N=\max(|p|,q)\)
\[
 \log N < 3^{39}4^{90}10^{24}10^7\cdot21 < 10^{106}.
\]
As \(a\le20N^2,\ d\le42N^2\), we have \((1+\sqrt2)^{8k+1}<80N^2\). Taking logarithms yields \(0\le k<10^{107}\). [Published height bound](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7437.pdf#page=4)

The [modular certificate](b6-index-certificate.json) and [direct verifier](b6-index-verify.cjs) use only the square condition \(41+20v\). At each step the recorded classes of \(k\) modulo \(M\) are lifted to every possible class modulo \(fM\). For each test prime the verifier computes the starting power and the step \((3+2\sqrt2)^{8M}\) by binary exponentiation. It checks the period closes after \(f\) steps and retains only square residues. All arithmetic before modular reduction is exact. Across 64 steps and 511 prime tests the resulting modulus \(M\) has 128 decimal digits. The only two surviving classes are \(0\) and \((M-1)/4\). The size bound therefore forces \(k=0\). At \(b=0\) the two required squares are \(81\) and \(225\), respectively. This excludes the overlap for every positive integer parameter.

~~~sh
node b6-index-verify.cjs
~~~

## Integral charts retaining the two fixed inputs

Under a positive rescaling retaining \(3,6\), the first coefficient \(A\) divides both \(24\) and \(48\), so \(b=8k'/A\) has \(t=3b\) integral. The two first-factor squares must then be \(64t+81\) and \(512t^2+640t+225\). The second modulo five implies \(5\mid t,y\). Now \(v=16t/5+2\) is integral and \(v\equiv2\bmod16\). The eight successive second coordinates of \((3+2\sqrt2)^n\) are \(0,2,12,6,8,10,4,14\bmod16\). The pair returns to \((1,0)\) after eight steps. Thus \(n\equiv1\bmod8\) again, and the same certificate shows that \(b=0\). This covers all positive integral charts retaining both fixed inputs and both proposed extras.
