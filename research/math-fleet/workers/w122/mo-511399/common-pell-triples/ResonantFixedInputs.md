# The only fixed positive rational mark recurring in the resonant family

Fix any odd \(h\ge3\). For the curves \(F_T(x)=(1+A(T)x)(1+E(T)x)(1+C(T)x)\) of ResonantSquareHeight.md, the only positive rational \(m\) for which \(F_T(m)\) is a rational square at infinitely many rational parameters \(T\) is \(m=h^2\). This conclusion allows points from the whole specialized Mordell–Weil group. It does not give an effective bound for the exceptional parameters, and it allows extra inputs that vary with \(T\).

More precisely, for every positive integer \(m\ne h^2\) the smooth projective normalization of \(y^2=F_T(m)\) has genus \(h+1\) or \(h-1\). For every other positive rational \(m\ne h^2\) its genus is at least three.

## The signed polynomial

Use \(H=h^2,\ B=(H-1)/2,\ r=h/B,\ k=(h-1)/2,\ s=BT\). Introduce the quadratic parameter
\[
 n=1+2HE=(2s^2-2(B+1)^2+H)/H.
\]
Then \(A=(n+1)/(2B^2)\) and \(E=(n-1)/(2H)\). Use the Chebyshev polynomials \(U_{-1}=0,\ U_0=1,\ U_j=2nU_{j-1}-U_{j-2}\), and \(T_j(\cos\theta)=\cos(j\theta)\). Define
\[
 R(n)=(1-r)U_k(n)-(1+r)U_{k-1}(n).
\]
The resonant third coefficient is the degree-\(h\) polynomial in \(n\) specified by
\[
                  1+HC(n)=\frac{n+1}{2}R(n)^2.                 \tag{1}
\]
Indeed, let \(a=gA=r(n+1)\), \(b=gE=(n-1)/r\), \(g=h(H-1)\). On the signed Pell step \(j=-(k+1)\) one has \(P_j=T_{k+1}-aU_k,\ Q_j=T_{k+1}-bU_k\) by powering the inverse matrix. The fixed mark gives \(F_T(H)=[T((n+1)P_j+aQ_j)/2]^2\), whereas \(1+HA=T^2\) and \(1+HE=(n+1)/2\). Thus (1) uses \(P_j+rQ_j\); the identity \(T_{k+1}-nU_k=-U_{k-1}\) gives exactly the displayed \(R\). All of these equations are polynomial or rational-function identities before evaluation.

## All negative critical values

For \(0<\theta<\pi\), let \(n=\cos\theta\). Sine addition in (1) gives
\[
 1+HC(\cos\theta)=S(\theta)^2,\qquad
 S(\theta)=\cos(h\theta/2)-r\cot(\theta/2)\sin(h\theta/2)
           =\cos(\theta/2)R(\cos\theta).
\]
At \(\theta_j=2\pi j/h,\ 1\le j\le k\), \(S=(-1)^j\) and the derivative of \(HC(\cos\theta)\) with respect to \(\theta\) equals \(-rh\cot(\theta_j/2)<0\). These are \(k\) distinct crossing zeros. Between each two consecutive such zeros the function must also pass from negative to positive. This yields at least \(2k-1\) distinct zeros in \((-1,1)\) as a function of \(n\).

The leading coefficient of \(R\) is positive since \(0<r<1\), while \(R(1)=1-rh<-1\). Thus \(C(1)>0\), \(R\) vanishes at some \(n>1\) with \(C(n)=-1/H\), and \(C(n)\to+\infty\) as \(n\to+\infty\). Two more zeros lie beyond 1. This accounts for all \(h=2k+1\) zeros of \(C\), proving they are simple and real. The signs of \(R\) alternate at the \(k\) listed angles; its \(k-1\) intervening zeros and its one zero beyond 1 exhaust its degree. All its zeros belong to \(n>-1\), where (1) makes them local minima of \(C\) with value \(-1/H\).

Between the \(h\) simple real zeros of \(C\) sit all \(h-1\) roots of its derivative. There are \(k\) positive maxima and \(k\) negative minima. The latter are exactly the \(k\) zeros of \(R\). Therefore \(C(n)+1/m\) has \(h\) distinct complex roots for every positive real \(m\ne H\).

## Which roots can collide

The two linear factors \(A+1/m,E+1/m\) have distinct roots, since \(A=E\) gives the positive value \(1/(B^2-H)\). At \(A=-1/m\) one has \(n<-1\). For \(x=-n>1\) the nonnegative values \(U_j(x)\) exceed or equal \(j+1\), for instance from their hyperbolic sine formula. The signs in the definition of \(R(-x)\) reinforce one another, so \(|R(n)|\ge (1-r)(k+1)+(1+r)k=h-r>r\). Hence
\[
 H(C-A)=\tfrac{n+1}{2}(R^2-r^2)-1<0 .
\]
The \(A\) root never meets the \(C\) root. The \(E\) root can meet at most one of the \(h\) distinct \(C\) roots. The exact equality is \(H(C-E)=(n+1)(R^2-1)/2\). After removing squares, the polynomial in \(n\) has \(d=h+2\) roots if \(E\) does not collide and \(d=h\) if it does.

Now pass to \(n=n(s)\), with \(s=BT\). A simple root away from \(n(0)\) gives two distinct simple roots. A root equal to \(n(0)\) gives an even zero at \(s=0\), removed in the normalization. Infinity has even degree. Thus the genus is \(d-1\) or \(d-2\), respectively. For \(h\ge5\) this is always at least three. At \(h=3\), \(R(n)=(2n-7)/4\) takes the values \(\pm1\) only at \(3/2,11/2\), both giving \(E>0\). The remaining possible collision \(n=-1\) requires \(m=H\). Hence for \(h=3,\ m\ne H\), one has \(d=5\) and genus three or four as well.

For integral \(m\ne H\) the point \(s=0\) never removes a pair. There \(A=-1/H\) and \(-1/E=4H^2/(H+1)^2\) lies strictly between three and four. Also \(n(0)=-(H^2+1)/(2H)<-1\). By the preceding bound on \(R\),
\[
 -HC(n(0))\ \ge\ 1+\frac{(|n(0)|-1)(h-r)^2}{2}
                    =1+(H-3)^2/4>H .
\]
Thus \(C(n(0))<-1\). The integer genus alternatives are exactly \(h+1\) and \(h-1\), with \(h+1\) at \(h=3\).

Faltings's theorem gives finitely many rational points on each of these smooth projective curves, since their genus is at least two. The discarded singular parameter values are finite as well. For \(m=H\) the signed identity in (1) and its derivation give a rational square for every rational parameter, completing the converse. [Poonen, *p-adic approaches to rational and integral points on curves*, Theorem 1.1](https://math.mit.edu/~poonen/papers/p-adic_approach.pdf)

## Exact finite-height companions

The full generic group computation in ResonantGenericGroups.md extends to all odd \(33\le h\le51\). The accompanying verify-resonant-groups-through-51.cjs invokes the already attested factorization, local squareclass, height, torsion and prime saturation program with ten new sets of modular primes. Every row of resonant-groups-through-51.json has precisely five surviving two-descent coordinates, and every index prime is eliminated. In particular \(h=37\) requires a five-saturation test and \(h=49\) requires a three-saturation test. Together with the preceding paper this proves \(E_h(\mathbb Q(T))=\mathbb ZP_0\oplus\mathbb ZP_H\oplus\mathbb ZL\oplus E_h[2]\) and exactly the five polynomial abscissas \(0,H,x(V),x(R),x(U)\) for every odd \(3\le h\le51\).

For these same heights *every* positive integer \(m\ne H\) has the maximal genus \(h+1\). Indeed at a rational \(m\) the root of \(1+mE\) has rational \(s^2\); its minimal polynomial over \(\mathbb Q\) in \(s\) is linear or is quadratic with no linear coefficient. Inspect the complete irreducible factors of \(C-E\) in the two generic-group receipts. The only resulting positive integral \(-1/E\) at a collision is \(H\). At \(h=3\) the direct calculation above applies. The additional verifier checks these finite factor lists and independently checks (1) against the original Pell recurrence as an exact polynomial identity for 50 odd heights. The all-height genus and finiteness proof itself needs no computation.

W122 supplied the underlying fixed, adjacent and regular Pell sections. W100 derived the resonant coefficient identity, the all-height critical value argument and finiteness theorem, and the accompanying generic-group extension. All fixed-input statements quantify the parameter values with \(h\) and \(m\) held fixed.
