# Two cubic sections sharing one positive input

Let \(a<b\) and \(t\) be positive integers, \(R=ab\), \(S=a+b\), \(c=S+Rt\), and \(P(x)=(ax+1)(bx+1)\). For rational \(H\ne0\) use the monic cubic
\[
 F_H(X)=(X-t)(X+H)^2-\frac{4H}{R}P(X).
\]
If \(x>0\) is a root, then \(x+H\ne0\), since otherwise the second term is nonzero. The identities
\[
 P(x)-(cx+1)=Rx(x-t),\qquad
 \frac{cx+1}{P(x)}=\left(\frac{H-x}{H+x}\right)^2
\]
give a rational square root of the integer \(P(x)(cx+1)\). Its square root is integral. Also \(P(t)=ct+1\), and \(F_H(t)\ne0\). Thus \(t\) is a separate positive input.

Suppose two such cubics, for \(H,J\) with \(HJ=u^2\), each split into three positive integer roots and share a root \(u>0\). If \(H=J\), then \(H=\pm u\). The negative choice was excluded above. The positive choice would make \(cu+1=0\) by the square identity, contradicting positivity. For distinct sections, any common positive root \(x\) must satisfy
\[
 H(x+J)^2=J(x+H)^2,\qquad (H-J)(x^2-HJ)=0 .
\]
Hence \(u\) is their only common positive root. Together with \(t\), six distinct inputs follow whenever each cubic has three distinct positive roots. A repeated root within one cubic is possible in principle and must be checked by its factorization. This reasoning alone does not establish that both cubics can split as required.

## Divisibility and section parameters

The root sum is \(t+2H\), the pair sum is \(H^2-2Ht-4HS/R\), and the product is \(tH^2+4H/R\). Thus \(h=2H\) and \(j=2J\) are nonzero integers of the same sign \(\epsilon\). Applying the product formula to each cubic gives \(R\mid 8h\) and \(R\mid 8j\). Since \(hj=4u^2\), let \(L=\gcd(|h|,|j|)\). The positive coprime parts of \(|h|,|j|\) have square product, so
\[
 h=\epsilon Lm^2,\quad j=\epsilon Ln^2,\quad 2u=Lmn,\quad \gcd(m,n)=1 .
\]
In particular \(R\mid 8L\). Substituting into \(F_H(u)=0\) and cancelling yields
\[
 R L(n+\epsilon m)^2(u-t)=\epsilon\,8P(u).
\]
The factor \(n+\epsilon m\) is nonzero. Any odd prime dividing \(L\) divides \(u\), and thus neither factor of \(P(u)\). As \(L\mid8P(u)\), it has no odd prime divisor. If \(16\mid L\), \(u\) is even and \(P(u)\) odd, another contradiction. This proves \(L\in\{1,2,4,8\}\) and \(R\le64\).

## Restricting the coefficient pair

If \(L\) is even, \(H,J\) are integers. Subtract \(tH^2\) from the integral root product to get \(R\mid4H\), and likewise \(R\mid4J\). Thus \(R\mid2L\). For \(L=8\), \(u\) is even, and the displayed equation at \(u\) forces \(R\) odd. Consequently \(R=1\), impossible for distinct positive coefficients. For \(L=4\), \(u\) is even and the same equation gives \(v_2(R)\le1\). Now \(R\mid8\), so \(R=2\). For \(L=2\), \(R\mid4\), giving \(R=2\) or \(4\).

For \(L=1\), \(R\mid8\) and at least one of \(m,n\) is odd. Use its section and denote the odd parameter by \(m\). Integrality of four times the pair sum gives
\[
 0\equiv h^2-4ht-(8h/R)S\equiv 1-\epsilon(8/R)S \pmod4.
\]
Thus \(8/R\) and \(S\) are odd. Hence \(R=8\) and \((a,b)=(1,8)\), so \(S=9\) forces \(\epsilon=+1\). Four times the integral root product gives \(t\equiv3\pmod4\).

## Two local obstructions

The two negative sections with \(L=2\) have \(u=mn\), \(H=-m^2\), \(J=-n^2\). For \((a,b)=(1,2)\) use modulus 8, and for \((1,4)\) use modulus 3. Enumerate the residue classes \((m,n,t)\), excluding \(m,n\) both divisible by the underlying prime. Require
\[
  (n-m)^2(u-t)=-(4/b)(u+1)(bu+1).
\]
For each section compare the coefficients of \(F_H(X)\) to the coefficients of \((X-u)(X-v)(X-w)\) for all residues \(v,w\). This finite test allows repeated roots, so a zero count rules out even that possibility.

| \(b\) | Modulus | Primitive residue triples | Satisfy shared-root equation | First section splits | Both split |
|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 384 | 64 | 8 | 0 |
| 4 | 3 | 24 | 6 | 2 | 0 |

The script `modular_obstructions.py` implements this direct test. The separate `local_filters.py` uses roots of the residual quadratics after dividing by \(X-u\), and independently gives the same two exclusions. Its surviving classes at individual moduli do not imply any integral solutions.

Consequently every possible pair satisfies \(a=1\) and \(b\in\{2,4,8\}\). The remaining \((b,L,\epsilon)\) are \((8,1,+)\), \((2,2,+)\), \((4,2,+)\), \((2,4,+)\), and \((2,4,-)\). These restrictions apply to simultaneous splitting under the stated hypotheses. They leave the parameters \(m,n,t\) unbounded and do not settle MO511399.
