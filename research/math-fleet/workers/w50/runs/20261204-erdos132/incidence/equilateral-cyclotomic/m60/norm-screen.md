# A finite dyadic screen for conductor 60

Write \(b=\zeta_{60}^k g^j\) using dyadic-generators.md. For a nonreal site \(w\) in a potential one-rare set, the normalized diameter is \(0,1\), and \(a=w/\bar w\), \(b=(1-w)/(1-\bar w)\), \(c=b/a\ne1\) with \(c\in\mu_{60}\). The formula \(w=(1-b)/(1-c)\) and integrality of \(1/w\) give \(v(1-b)\le v(1-c)\) at every odd prime of the field. Since \(b\) is dyadic, \(v(1-b)\ge0\) there. The two dyadic valuations of \(b\) are \(\pm j\). At nonzero exponent the two valuations of \(1-b\) are therefore \(0,-|j|\), and their residue degrees are both four. Hence
\[
  2^{4|j|}N_{K/\mathbb Q}(1-b)
\]
is a positive odd integer dividing the odd part of \(N(1-c)\). This last norm is one unless \(c\) has prime-power order, in which case it is a power of that prime. Its possible odd parts here are \(1,3^8,5^4\). Since \(w/(1-w)\) is an everywhere-unit and \(1-w=c(a-1)/(1-c)\), exactly the same normalized norm holds for \(a=b/c\).

The same numeric bounds apply to real sites. Fix such \(w\) and let \(x\) be a real site distinct from the anchors. Set \(\lambda=(x-w)/(x-\bar w),\,\gamma=\lambda/a,\,\delta=\lambda/b=\gamma/c\). These are dyadic units of modulus one, and \(\gamma,\delta,\lambda\ne1\). The identities
\[
 x=w\frac{1-\gamma}{1-\lambda},\qquad
 1-x=(1-w)\frac{1-\delta}{1-\lambda},\qquad
 \frac1x=\frac{a}{w}+\frac{1-a}{w(1-\gamma)}
\]
show \(v(1-\gamma)\le v(1-a)-v(w)=v(1-c)\) at every odd prime. Here \(a/w\) and \(1/x\) are integral at this prime. Applying the reflected formula gives the same bound for \(\delta\). The quotient \((1-\gamma)/(1-\delta)\) is an everywhere-unit because both \(x/(1-x)\) and \(w/(1-w)\) are. Thus the same two-entry norm test works for the real catalogue without increasing the exponent range.

The adjacent program checks the necessary norm divisibility simultaneously modulo the split primes 65521 and 65761, by evaluating all 16 conjugates in each finite field. It tests 245,760 positive-exponent inputs \(1\le j\le4096,\,0\le k<60\). There are 115 modular survivors, all with \(j\in\{1,2,3,4,5,6,8,10\}\). Conjugating covers the negative exponents. Other exponents have not been excluded by this finite replay; an independent effective exponent bound is necessary for an all-exponent conclusion.
