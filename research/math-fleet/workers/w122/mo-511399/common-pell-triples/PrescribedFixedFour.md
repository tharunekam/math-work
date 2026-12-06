# Prescribing the fixed height in a four-mark primitive Pell construction

Let \(0<a<b\) be integers with \(ab+1=N^2\). Put
\[
  (P_j,Q_j)^{\mathsf T}=
  \begin{pmatrix}N&a\\ b&N\end{pmatrix}^{j}(1,1)^{\mathsf T},
 \quad u=u_j=(P_j^2-1)/a,\quad v=u_{j+1},\quad w=Nu+P_jQ_j.
\]
Choose \(C=a+b+2(N+1)w>0\). Divide the coefficients by \(g=\gcd(a,b,C)>0\) and multiply all marked arguments by \(g\). Thus a mark means a positive integer \(x\) for which \((1+(a/g)x)(1+(b/g)x)(1+(C/g)x)\) is a square.

**Theorem.** In this orbit, a prescribed positive integer \(m\) can occur as the smaller fixed mark
\[
                        m=\frac{ga}{2(N+1)}
\]
together with the two adjacent marks \(gu,gv\) and the regular mark \(2gw/(N-1)\), all positive, integral and distinct, **if and only if \(m\) is odd and \(\nu_3(m)\ne1\)**. For each such \(m\) the construction gives infinitely many primitive coefficient triples. It has four marks and leaves the five-versus-six input problem open.

Every positive integer \(m\), including the excluded four-mark heights, can occur as the fixed square mark alone. Put \(z=m+1,\ B=z+m^2z^2,\ T=1+2m^2z\) and choose \(r=1+4m^2i\), \(i\ge1\). Set \(A=4mB,\ E=(r^2B-1)/m,\ a=rA,\ b=rE,\ N=2r^2B-1\). Then \(E\equiv1\bmod m\), \(E\) is odd, and it is coprime to \(B\), giving \(\gcd(A,E)=1\). The identities \(ab+1=N^2,\ 1+mA=T^2,\ ra=2m(N+1)\) hold. Moreover \(r\mid C\) on every integral orbit step, so that the normalized fixed mark is exactly \(m\).

## Identities and local exclusions

Write \(A=a/g,\ E=b/g\). The original Pell relations give \(P_j^2=1+au,\ Q_j^2=1+bu\). Expansion of the next matrix step gives
\[
 v=a+b-u+2Nw,\qquad w^2=uv+1,\qquad C=u+v+2w.
\]
They prove \(1+Cu=(u+w)^2\) and \(1+Cv=(v+w)^2\). For \(x=2w/(N-1)\) one has \((1+ax)(1+bx)=1+Cx\), so the regular product is a square. For \(h=a/[2(N+1)]\),
\[
         (1+ah)(1+bh)(1+Ch)
           =\frac{1+ah}{4}\big((N+1)P_j+aQ_j\big)^2 .
\]
The squared factor is nonzero for \(u\ge0\), even if the Pell coordinates have differing signs, since \((N+1)^2P_j^2-a^2Q_j^2=(N+1)^2-a^2+2a(N+1)u>0\). Therefore an integral fixed mark that yields a square has \(1+mA=T^2\) for an integer \(T\); here a rational square which is an integer is an integer square.

Setting \(L=mE\), the definition of \(m\) and \(ab+1=N^2\) imply
\[
          N-1=2L,\qquad g^2 A=4m(1+mE),\qquad
          g^2(T^2-1)=4m^2(1+mE).
\]
Regular integrality is \(L\mid gw\). With \(D=a+b\), the following congruence records \(w\) for every orbit index:
\[
                      w\equiv D j(j+1)+2j+1\pmod L.
\]
Indeed \(N\equiv1\), \(ab\equiv0\bmod L\). The off-diagonal part of the matrix squares to zero modulo \(L\), so \(P_j\equiv1+ja,\ Q_j\equiv1+jb\). The recurrence for \(u_j\) above yields \(u_{j+1}-u_j\equiv D(2j+1)+2\), with \(u_0=0\). This derivation also applies at negative integer indices.

If \(2\mid m\), write \(e=\nu_2(m)\) and \(f=\nu_2(g)\). Then \(T\) is odd and \(\nu_2(T^2-1)=2(1+e-f)\ge3\). The even valuation is at least four, so \(f<e\). Regular integrality would force \(w\) even, whereas the displayed quadratic is odd.

If \(\nu_3(m)=1\), the same identities give \(3\nmid g\), \(\nu_3(T^2-1)=2\) and \(3\mid A\). Regular integrality forces \(3\mid w\). If \(3\mid E\) then \(3\mid a,b,C\), contrary to \(3\nmid g\). Thus \(D\) is a unit modulo three. The quadratic in \(j\) has discriminant \(D^2+4\equiv2\bmod3\) and cannot vanish. This proves necessity.

## An integral progression for every remaining height

Suppose \(m\) is odd and \(\nu_3(m)\ne1\), so either \(3\nmid m\) or \(9\mid m\). Take \(d=1\) in the first case and \(d=3\) in the second. Set
\[
 h=m/d,\quad \alpha=m/d^2,\quad \eta=3/d,\quad
 t=m+(m+\eta)/2-\alpha,\quad z=1+mt,\quad B=z+h^2z^2,\quad T=1+2h^2z.
\]
For any \(i\ge1\), put
\[
 r=1+4m^2i,\quad g=dr,\quad A=4\alpha B,\quad L=r^2B-1,\quad
 E=L/m,\quad a=gA,\quad b=gE,\quad N=2r^2B-1 .
\]
Here \(B\) is even and \(L\) is odd. The quotient \(E\) is integral, and
\(E\equiv t+\alpha\equiv\eta/2\bmod m\), because
\((B-1)/m=t+\alpha z^2\) and \(r^2\equiv1\bmod4m^2\). Thus \(\gcd(E,m)=1\). Since \(mE=r^2B-1\), \(E\) is also coprime to \(B,r\). It is odd, so \(\gcd(A,E)=1\). Direct substitution gives \(a<b,\ ab+1=N^2,\ ga=2m(N+1)\) and \(1+mA=T^2\).

It suffices to make \(L\mid w\). Modulo \(E\), \(D=a\) is a unit and
\[
                      a^2+4=(4rhB)^2+4\equiv4T^2\pmod E .
\]
We may therefore take \(j=(-a-2+2T)/(2a)\bmod E\). At the prime powers of \(m\) coprime to three we have \(a\equiv0\), \(b\equiv dE\equiv3/2\), so \(j=-2\) solves the quadratic. If \(9\mid m\), then \(3\mid D\): the simple root \(j=1\bmod3\) lifts to the whole three-primary part of \(m\), because the derivative is \(2\bmod3\). The Chinese remainder theorem gives a progression \(j\bmod L\). On it \(g\mid C\), since \(r\mid2(N+1)\), and in the case \(d=3\) we have \(3\mid w\). Hence the actual normalization is exactly \(g\).

Along the positive tail of this progression, \(u\to\infty\), \(w/u\to\lambda=N+\sqrt{ab}\), and \(v/u\to\lambda^2\); these follow from \(P_j,Q_j>0\) and the displayed recurrences. As \(1<\lambda/L<\lambda^2\), the three growing marks eventually satisfy \(gu<gw/L<gv\), and all exceed \(m\). The coefficient \(C/g\) grows along this progression, giving infinitely many distinct triples.

## Controls and attribution

For all admissible \(m\le100\), the verifier tests four choices of \(r\) and three actual Pell indices in each CRT class. It exponentiates the original matrix modulo \(aL\), then reconstructs \(u\bmod L\) by exact integer division. There were 132 parameter pairs and 396 index checks with \(3\nmid m\), plus 24 parameter pairs and 72 index checks with \(9\mid m\). One example has \(m=1,r=5,A=48,E=299\), with \(j=7\bmod299\). A nonsquare example has \(m=5,r=101,A=220920,E=22536049\), with \(j=90149498\bmod112680245\). [Verifier](verify-prescribed-fixed-four.cjs) · [Recorded output](prescribed-fixed-four.json)

W122 supplied the standard Pell family, its fixed and regular sections, and the quadratic congruence for the regular mark. W100 derived the prescribed-height construction, the local exclusions, and the CRT argument in response to the two-fixed-height obstruction. The finite replay is an independent evaluation of these formulas.
