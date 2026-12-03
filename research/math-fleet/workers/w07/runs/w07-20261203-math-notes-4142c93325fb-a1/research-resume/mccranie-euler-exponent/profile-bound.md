# A uniform bound for the Euler exponent on three primes

**Theorem.** Suppose \(k\ge3\) is odd, \(k\sigma(n)=(k+1)n+k-1\), and \(n\) has exactly three distinct prime divisors. In the Euler decomposition \(n=p^a r^b q^e\), with \(a,b\) positive even and \(q\equiv e\equiv1\bmod4\), one has

\[
                  e\in\{1,5,9,13\}.
\]

This bound is independent of \(k,p,r,a,b\). It uses no interval scan.

## Saturating the Euler factor

Put \(M=p^a r^b,\ S=\sigma(M),\ N=k+1,\ T=N/k\). All three primes are \(>k\). The previous audit gives \(D=NM-kS>0\) and

\[
 g=NM-qD>0,\qquad q^e g=kS+(k-1)(q-1).
\]

Assume \(e\ge5\). Then \(q^5<k(S+q)\), since \(g\) is a positive integer. If \(q\ge S\), this gives \(q^4<2k\), contrary to \(q>k\). Thus \(q<S\). The excess when the Euler factor is replaced by its infinite geometric sum is

\[
 \delta=\frac{q}{q-1}\frac{S}{M}-T
       =\frac{g}{k(q-1)M}
       <\frac{2S/M}{q^e(q-1)}
       <\frac{8/3}{q^e(q-1)}. \tag{1}
\]

Here \(S/M<T\le4/3\).

For an ordinary prime \(s\) of exponent \(c\), allow the following consecutive states.

| State | Representative for \(\sigma(s^c)/s^c\) | Denominator factor | Threshold to advance | Local error bound |
|---|---|---:|---:|---:|
| Omitted | \(1\) | \(1\) | \(s-1\) | \(1/(s-1)\) |
| Saturated | \(s/(s-1)\) | \(s-1\) | \(s^c(s-1)\) | \(1/[s^c(s-1)]\) |
| Exact | \(\sigma(s^c)/s^c\) | \(s^c\) | none | zero |

Let \(B\) be the product of the two indicated denominator factors and \(L\) the product of the two representatives times \(q/(q-1)\). The numerator of \(L\) in that display is odd, including at an exact ordinary prime because \(c\) is even. Since \(q-1\) is even, \(v_2(L)<0<v_2(T)\). Hence

\[
                  |L-T|\ge\frac1{k(q-1)B}. \tag{2}
\]

Write \(\Lambda=3k(q-1)\). At every state either an unresolved ordinary slot can advance at threshold at most \(\Lambda B\), or \(q^e\le KkB\), where \(K=28\) for \(q\ge13\) and \(K=96\) for \(q=5\). There are no other possible Euler primes below 13.

Indeed, if all unresolved thresholds exceed \(\Lambda B\), multiply the error bounds by \(k(q-1)B\). For \(q\ge13\), changing one ordinary local factor changes the full product by at most \(65/48\) times the local error: \(q/(q-1)\le13/12\) and the other ordinary factor is at most \(5/4\). If also \(q^e>28kB\), (1) and the two ordinary slots give a total strictly below

\[
            \frac{2(65/48)}3+\frac{8/3}{28}
            =\frac{65}{72}+\frac{2}{21}<1 .
\]

This contradicts (2). For \(q=5\) the other primes are \(\ge7\), and the coefficient is at most \((5/4)(7/6)=35/24\). The corresponding sum is \(35/36+(8/3)/96=1\), with strict error bounds. The same argument applies if only one or no slots remain unresolved.

## Denominator growth with two even exponents

Start from \(B=1\) and use the preceding alternative. Each advance either introduces \(s-1\le\Lambda B\), or replaces its factor \(s-1\) with \(s^c\le\Lambda B/(s-1)\). The process stops at the bound \(q^e\le K k B\) after at most four advances. We claim that at every reachable stage \(B\le\Lambda^6\).

If the first ordinary slot, say \(s\), becomes exact before the other is introduced, \(s^c\le\Lambda\). The other prime \(t\) then has \(t-1\le\Lambda^2\); if made exact it has \(t^f\le\Lambda^2\). All denominators in this path are at most \(\Lambda^3\).

Otherwise let \(s\) be introduced first and \(t\) second. Write \(U=s-1\le\Lambda,\ V=t-1\le\Lambda U\). Before either becomes exact \(B\le\Lambda^3\). If \(t\) becomes exact first, \(t^f\le\Lambda U\le\Lambda^2\) and subsequently \(s^c\le\Lambda t^f\le\Lambda^3\), so \(B\le\Lambda^5\).

The remaining order gives

\[
 U\le\Lambda,\quad V\le\Lambda U,\quad s^c\le\Lambda V,\quad t^f\le\Lambda s^c.
\]

Before the last step \(B=s^cV\le\Lambda^5\). For the last step:

* If \(c=2\), then \(s^ct^f\le\Lambda(\Lambda+1)^4\le\Lambda^6\), since \(\Lambda\ge36\).
* If \(c\ge4,\ f=2\), then \(s^{c-1}<\Lambda^2\) and \(t\le\Lambda s\). Thus \(s^ct^2<\Lambda^{2+2(c+2)/(c-1)}\le\Lambda^6\).
* If \(f\ge4\), then \(t^{f-1}<\Lambda^2\) and \(s^c<\Lambda t\). Thus \(s^ct^f<\Lambda^{1+2(f+1)/(f-1)}\le\Lambda^{13/3}\).

This proves the claim for complete and partial paths.

## Finishing the bound

If \(q\ge13\), then \(q^e\le 28k[3k(q-1)]^6<20412q^{13}<q^{17}\), since \(13^4>20412\). If \(q=5\), then \(k=3\) and \(q^e\le96\cdot3\cdot36^6=626913312768<762939453125=5^{17}\). Together with \(e\equiv1\bmod4\) this proves the theorem.
