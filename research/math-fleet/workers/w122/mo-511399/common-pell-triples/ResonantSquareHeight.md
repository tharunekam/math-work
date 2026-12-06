# Four prescribed marks at a square height and all two-factor square inputs

Fix an odd integer \(h\ge3\). Put \(H=h^2,\ B=(H-1)/2,\ g=h(H-1)\), and choose a positive integer \(T>1\) with \(T^2\equiv 1+4H\bmod H^2\). There are infinitely many choices, including \(1+2H+tH^2\) for \(t\ge0\). Define
\[
 A=(T^2-1)/H,\quad E=(B^2A-1)/H,\quad
 a=gA,\quad b=gE,\quad N=1+2HE,\quad j=-(h+1)/2.
\]
Use the signed standard Pell orbit
\[
 (P_s,Q_s)^{\mathsf T}=
 \begin{pmatrix}N&a\\b&N\end{pmatrix}^s(1,1)^{\mathsf T},\quad
 u_s=(P_s^2-1)/a,\quad w=Nu_j+P_jQ_j,\quad C=(a+b+2(N+1)w)/g .
\]
The three coefficients \(A,E,C\) are distinct positive integers of common gcd one. For \(F(x)=(1+Ax)(1+Ex)(1+Cx)\) four strictly increasing positive square inputs are
\[
 H,\qquad g u_{j+1},\qquad gw/(HE),\qquad gu_j .
\]
Moreover, for **every** positive integer \(x\), the product \((1+Ax)(1+Ex)\) is square exactly when \(x=gu_s\) for some integer \(s\). Consequently, on this entire two-factor square locus, the additional condition for \(F(x)\) to be square is \(1+Cgu_s\) square.

For \(h=3,T=19\) the coefficients are \(40,71,28\,922\,671\). The four inputs in order are \(9,2544,10184,16\,646\,440\,800\). Their positive square roots are \(7\,755\,040,\ 36\,775\,396\,625,\ 294\,548\,481\,465,\ 615\,545\,916\,661\,732\,047\,199\).

## Deriving the parameters and checking the marks

In the standard construction of PrescribedFixedFour.md write \(m\) for the fixed mark, \(J=j(j+1)\) and \(K=2j+1\). The resonant equation \(4mJ+gK=0\) with \(J>0\) forces \(K<0\) and \(g=-4mJ/K\). The separate regular-input condition \(mE\mid 4mJ+g^2EJ+gK\) therefore gives \(m\mid g^2J\), or \(K^2\mid16mJ^3\). Since \(K\) is odd and coprime to \(J\), we obtain \(K^2\mid m\). Conversely, inserting \(g\) into \(E=g^2A/(4m^2)-1/m\) and multiplying through by \(mK^2\) shows \(m\mid K^2\). Thus \(m=K^2,\ h=-K,\ g=h(h^2-1)\), and \(g^2A=4m(1+mE)\) gives exactly the displayed \(A,E\). These deductions describe the resonant branch of the standard zero orbit.

Indeed \(A=kH+4\) with \(k\ge2\). For \(k=0\), \(4H+1\) lies strictly between the consecutive squares \((2h)^2,(2h+1)^2\). For \(k=1\), \((H+2)^2-3\) is strictly between consecutive squares. Thus
\[
 E=k(H-1)^2/4+H-2,\quad E-A=k(B^2-H)+H-6>0 .
\]
Here \(B^2-H>0\) since \(H\ge9\). The equality \(HE=B^2A-1\) gives \(\gcd(A,E)=1\). One directly obtains \(N^2-ab=1,\ ga=2H(N+1)\). The recurrence
\[
 u_0=0,\quad u_{\pm1}=a+b\pm2N,\qquad
 u_{s+1}+u_{s-1}=(4N^2-2)u_s+2(a+b)
\]
proves integrality in both directions. The quadratic congruence \(w\equiv(a+b)J+K\bmod HE\) follows by expanding the matrix modulo \(HE\), as in PrescribedFixedFour.md. Multiplying by \(g\), use \(g^2A=4H(1+HE)\) and \(H\mid g^2\) to get \(gw\equiv4HJ+gK=0\bmod HE\). Also \(h\mid w\), since \(h\) divides \(HE,a,b,K\). As \(2(N+1)=4B^2A\), this gives \(g\mid2(N+1)w\), proving \(C\) integral.

Since \(b-a>2\), \(u_{-1}>0\) follows by squaring \(a+b>2N\). The recurrence gives positive and strictly increasing \(u_{-s}\) for \(s\ge1\). For \(j\le-2\) it gives \(u_j>2(a+b)\) and \(u_j>(4N^2-3)u_{j+1}\). Write \(u=u_j,v=u_{j+1}\). The standard identities \(2Nw=u+v-a-b,\ w^2=uv+1\) show \(w>0,\ v<w/(HE)<u\). Since \(g>H\), this proves the four strict inequalities and \(C>E>A\). The square identities are \(1+gCu=(u+w)^2,\ 1+gCv=(v+w)^2\), the regular-mark identity \((1+Ax)(1+Ex)=1+Cx\) at \(x=gw/(HE)\), and the fixed-mark identity \(F(H)=[T((N+1)P_j+aQ_j)/2]^2\). Since the values are integers, these rational squares are integer squares.

## Classifying the two-factor square locus

Let \(d\) be the common squarefree part when \(1+Ax=dP^2,\ 1+Ex=dQ^2\). Applying any signed matrix power preserves integrality of the input and preserves \(EP^2-AQ^2=(E-A)/d\). Center \(\sqrt E P+\sqrt A Q\) in the multiplicative fundamental interval of \(N+\sqrt{ab}\), up to simultaneous sign. The norm estimate proved in PrescribedOrbitBounds.md yields \(dP^2\le (E-A)(N+1)/(2E)\) at a reduced input \(x_0\). Its integrality and \(A>1\) give \(x_0\ge0\), and elementary substitution gives
\[
 x_0\le (E-A)(1+HE)/(AE)-1/A
 =B^2-H-1/A-1/E .
\]
Suppose \(x=x_0>0\). Let \(y^2=(1+Ax)(1+Ex)\), \(U=1+Ax,\ K=B^2-H+x,\ K_0=B^2-H\). Since \(B^2U-H(1+Ex)=K\),
\[
 (2B^2U-K)^2-(2hBy)^2=K^2 .
\]
Both quantities before squaring are nonnegative integers and the first is larger, so their difference is at least one. Consequently \((K+1)^2\ge4B^2U\). Since \(1\le x<K_0\), we have \(K+1\le2K_0\), giving \(x<B^2/A<H/(4k)\).

Now let \(L=2kxH^2+[(8-2k)x+1]H-8x+3\). Direct expansion using the displayed formulas for \(A,E\) gives
\[
 L^2-(4hy)^2=H^2+[16kx(x-1)-10]H+(8x-3)^2 .
\]
For \(x=1\) the right side is \((H-5)^2>0\); for \(x\ge2\) it is positive term by term after grouping the middle coefficient. As \(x<H/(4k)\), the right side is strictly less than \((1+4x+4/k^2)H^2\le6xH^2\). But
\[
 2L-1>4k(1-1/H)xH^2\ge (64/9)xH^2 .
\]
Thus \((4hy)^2\) is strictly between consecutive squares \((L-1)^2\) and \(L^2\). This contradiction proves \(x_0=0\), hence \(d=1,\ |P|=|Q|=1\). The two relative sign choices give the same signed abscissa orbit because reversing the second sign interchanges \(s\) and \(-s\) in the first coordinate. Conversely the orbit equations show both factors are squares at every \(gu_s\).

## Exact finite searches

The accompanying program enumerates every pair \(3\le h\le51\) odd, \(2\le T\le50\,000\) satisfying the congruence. It verifies the four square identities on each of the 1,483 distinct parameter rows. It tests all positive integer inputs \(x\le5\,000\,000\) on each row. After filtering with 30 odd primes, 8,900 potential inputs remained across the rows. Exact integer square roots found no additional mark. This covers 7,415,000,000 model-input pairs.

In the signed index window \(|s|\le10^6\) the program removes the known indices \(0,j,j+1\), and tests \(1+gCu_s\) through full periods of the invertible two-term recurrence modulo successive odd primes. Every one of the remaining 2,965,997,034 model-index pairs fails at some prime at most 283. For indices outside the window, write \(\alpha=N+\sqrt{ab}\) and \(\rho_0=(\sqrt E+\sqrt A)/\sqrt{E-A}\). On all these rows \(N\ge1279,\ A,E<10^9,\ \rho_0<10^5\). As in PrescribedOrbitBounds.md, the norm gives \(x_s>\alpha^{2|s|}/(32AE\rho_0^2)\) for \(|s|>10^6\). This is greater than \(10^{5\,000\,000}\), since \(\alpha>10^3\) and \(32AE\rho_0^2<10^{30}\). Therefore the two adjacent marks are the only positive inputs through that bound with both the first product and \(F(x)\) square. Inputs without the first product condition have only been exhausted up to five million.

The checks strengthen the four-input lower bound on this family. They leave open whether another input exists outside the stated ranges and whether any primitive triple has six positive inputs. W122 supplied the fixed, regular and adjacent Pell sections. W100 derived the resonant family, the unrestricted two-factor square classification and the modular searches. The W122 nonprincipal Fibonacci construction uses a different family.

Run the adjacent verify-resonant-square-height.cjs with Node.js and compare standard output with resonant-square-height.json. The receipt records parameters and both test counts for each row.
