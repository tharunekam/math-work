# Regular inputs on all signed extensions of a Diophantine pair

Use the affine D-pair line $r=pu+e$, $e=\pm1$, $A=p^2u+2pe$, $B=(p+1)^2u+2(p+1)e$, $v=4r(A+r)(u+r)$, and $w=2r(r+u)-1$. Here $p\in\mathbb Q\setminus\{0,-1\}$ is fixed, with integral positive specializations $A,B,u,v$. The initial extension $u+v\pm2w$ in RegularQuadrupleFour.md can be replaced by any positive-index or negative-index coefficient on the complete bilateral orbit of zero for this pair.

Put $T_j(w)+S_j(w)\sqrt{w^2-1}=(w+\sqrt{w^2-1})^j$, with $T_0=1,S_0=0$. Taking the $j$th power of the matrix with rows $(w,u)$ and $(v,w)$ gives the coefficient
\[
 C_j=(u+v)S_j(w)^2+2T_j(w)S_j(w).
\]
It has both prescribed square factors. For every fixed signed $j\ne0$, an additional positive regular input $g(C_j-A-B)/(AB)$ at infinitely many integral specializations requires $|j|=1$ and the unique pencil already classified there ($p=3$ or its exchange $p=-4$). Here $g=\gcd(A,B,C_j)$ and the named last coefficient supplies the regular extension.

Indeed $g$ divides the bounded gcd of the two fixed affine polynomials $A$ and $B$. By polynomial division the rational function $(C_j-A-B)/(AB)$ must be a polynomial: the polynomial part has bounded denominator at integral $u$, while the remainder tends to zero. At $A=0$, $u=e(1-w_0)/2$, $v=-2e(w_0+1)$, $B=-e(w_0+3)/2$, with $w_0=1+4/p$. At $B=0$ the quantities are $u=e(w_1-1)/2$, $v=2e(w_1+1)$, $A=e(w_1+3)/2$, with $w_1=1-4/(p+1)$. Both endpoint evaluations of the polynomial divisibility must hold. Each takes the form
\[
 (5w+3)S_{|j|}(w)^2\ \pm\ 4T_{|j|}(w)S_{|j|}(w)=w+3.
\]
If $p>0$ or $p<-1$, at least one endpoint has $w>1$. If $-1<p<0$, both endpoints have $w<-3$. For $|w|>1$ and $|j|\ge2$, the geometric-series expression for $S_{|j|}$ gives $|S_{|j|}|>1$; and $T_{|j|}^2=1+(w^2-1)S_{|j|}^2$ gives $|T_{|j|}/S_{|j|}|\le|w|$. At $w>1$ the left side is at least $(w+3)S_{|j|}^2>w+3$. At $w<-3$ it is at most $(w+3)S_{|j|}^2<w+3$. This eliminates all higher signed extensions. The two first-index orientations were treated in RegularQuadrupleFour.md.

## The complementary fixed-marked-height sieve

For the first-index orientation $\sigma=\pm1$ write $L=A+r-\sigma$, $C=u+v+2\sigma w$. The identity $w=2uL+2\sigma u+1$ gives
\[
 R-4gu=\frac{2g(2\sigma u+1)}{L},\qquad
 R=\frac{g(C-A-B)}{AB}.
\]
Since $g$ divides both $A$ and $B=A+u+2r$, and $r^2\equiv1\pmod g$, necessarily $g\mid u^2-4$. For each fixed positive integral $u\ne2$ an integral regular input forces
\[
 L\mid2(u^2-4)(2\sigma u+1),\qquad
 (2r+u)^2=u^2+4u(L+\sigma)+4.
\]
Try each signed divisor and both square-root signs. Recover $A=(r^2-1)/u$ and test the coefficients and input directly. This covers all positive coefficient sizes.

For $u=2$, $r$ must be odd. Writing $r=2s+1$ gives $A=2s(s+1)$ and $B=2(s+1)(s+2)$, so $g\le2|r+1|$. Also $2L=(r+1)^2-2(\sigma+1)$. From the integral difference formula, $|L|\le2g|4\sigma+1|\le20|r+1|$. Therefore $|r+1|\le41$ and a finite direct check suffices. The two finite-divisor conditions address both choices of a small parameter without imposing an upper bound on the other.
