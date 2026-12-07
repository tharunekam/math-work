# The exact limiting normalized permanent of the scaled path-distance matrix

Let \(D_n=(|i-j|)_{1\le i,j\le n}\). For \(n\ge3\) let \(S_n=U_nD_nU_n\) be its symmetric doubly stochastic scaling, and let
\[
 H_n=\frac{\operatorname{per}S_n}{n!/n^n}.
\]
There is a unique \(0<s<1\) satisfying
\[
 2s\int_0^s e^{t^2}\,dt=e^{s^2}.
\]
Then
\[
 \lim_{n\to\infty}H_n=
 \left(\frac{8s^4}{\,1+2s e^{s^2}\int_0^s e^{-t^2}\,dt\,}\right)^{1/2}
 \ \in\ (1.1912269861768,\ 1.1912269861773).
\]
This is a limit for the specific scaled natural distance matrix. The numerical interval encloses the limit; using it as an upper or lower bound at a specified finite \(n\) would require a discretization bound.

## Limit of the finite scalings

Put \(a_i=n(U_n)_{ii}\), \(x_i=(i-\tfrac12)/n-\tfrac12\), and \(g_n(t)=n^{-1}\sum_j |t-x_j|a_j\). Thus \(g_n(x_i)=1/a_i\). Positive scaling is unique for \(n\ge3\), for example by strict convexity of the exponential scaling functional in log coordinates: its Hessian along \(v\) is a strictly positive weighted sum of \((v_i+v_j)^2\) over all off-diagonal pairs. Existence follows directly by minimizing that coercive functional, or from symmetric Sinkhorn scaling for a matrix with positive weights off its diagonal. For the coercivity argument, the functional may be written \(\sum_{i<j}D_{ij}\exp(y_i+y_j)-\sum_i y_i\); distribute the linear term uniformly over pair sums with coefficient \(1/(n-1)\). Each resulting one-variable summand is bounded below and coercive; the pair sums determine \(y\) injectively for \(n\ge3\). Reflection therefore preserves the scaling. Convexity of \(g_n\) gives its minimum, and the largest \(a_i=M\), at the middle site(s).

Here is a self-contained coarse bound to justify compactness. At interior sites \(\Delta^2 g_n(x_i)=2a_i/n^2\). On each side of a central site, symmetry and summation of the differences give \(g_n(x_{i\pm j})\le 1/M+M(j+1)^2/n^2\) as long as both sites exist. In odd order the first outward increment is \(a_i/n^2\); in even order the central increment is zero and either outward first increment is at most \(2M/n^2\). The central row equation therefore gives
\[
 1\ge2\sum_{j=1}^{\lfloor n/2\rfloor-1}
 \frac{j}{n^2/M^2+(j+1)^2}.
\]
If \(M\ge16,\ n\ge256\), restrict to \(\lceil n/8\rceil\le j\le\lfloor n/2\rfloor-1\). Then \(n^2/M^2\le j^2/4,\ (j+1)^2\le(33/32)^2 j^2\); each summand including 2 is at least \(3/(2j)\ge3/n\). There are at least \(3n/8-2\) such integers, contradicting \(1\ge(3/n)(3n/8-2)\). Thus \(M<16\). Also \(g_n(t)\le M\) everywhere. At sites \(g_n(x_i)>1/16\); symmetry and the piecewise linear minimum give the same bound throughout the interval. The functions have Lipschitz constant at most \(16\).

Consequently every subsequence has a further uniformly convergent subsequence. With \(g\) a limit and \(w=1/g\), passing to midpoint Riemann sums gives
\[
 g(t)=\int_{-L}^L|t-u|w(u)\,du,\qquad L=1/2.
\]
The positive even function satisfies \(g''=2/g,\ g'(0)=0,\ g(L)=L g'(L)\). Write \(s=g(L),\ a=g(0)\). The first integral on the right half is \((g')^2=4\log(g/a)\). With \(v=\sqrt{\log(g/a)}\) one has \(dt=a e^{v^2}\,dv\) and \(v(L)=s\), since \(L=1/2\). Therefore \(a=s e^{-s^2}\) and \(L=a\int_0^s e^{v^2}\,dv\). The difference \(2s\int_0^s e^{v^2}\,dv-e^{s^2}\) has derivative \(2\int_0^s e^{v^2}\,dv>0\) for \(s>0\). The numerical bracket below gives a root before 1. The initial value \(a\) and hence \(g,w\) are unique. The full sequence of scales converges uniformly on the sites to \(w\).

## From finite permanents to a determinant

The embedded finite stochastic operators have piecewise constant kernels \(a_i|x_i-x_j|a_j\) on the \(i,j\) midpoint cells. They converge uniformly and in Hilbert–Schmidt norm to \(S(t,u)=w(t)|t-u|w(u)\). Their nonzero spectra are those of the original matrices. With \(J\) the constant projection, \(B_n=J-S_n\succeq0\), \(B_n\mathbf1=0,\ \operatorname{tr}B_n=1,\ (B_n)_{ii}=1/n\) in the finite coordinates. For positivity, given \(x\perp\mathbf1\) shift it by a constant to obtain \(\sum a_i(x_i+c)=0\); the centered path-distance quadratic form is minus twice the sum of the squared partial sums. The added constant contributes \(nc^2\) in the stochastic form.

In the limit \(B=J-S\succeq0\) has at least two strictly positive eigenvalues: on the subspace \(\int f=0,\ \int wf=0\), its quadratic form is \(2\int_{-L}^L(\int_{-L}^t wf)^2 dt>0\) whenever \(f\ne0\). Fix a two-dimensional subspace there. On its unit sphere the form has strictly positive minimum. Operator-norm convergence gives a uniform positive lower bound \(\delta\) on the second eigenvalue of \(B_n\), by the variational principle, for all sufficiently large \(n\). Since \(B_n\) is positive with trace one, \(\operatorname{tr}B_n^2\le1-\delta\). Thus the centered-permanent expansion in the companion uniform-second-order.md applies with \(G=B_n,\ d=1,\ \beta=\sqrt{1-\delta}\). In particular \(H_n/\det(I-B_n^2)^{-1/2}\to1\).

For \(d_n(z)=\det(I-zS_n)\), the stochastic eigenvalue gives
\[
 \det(I-B_n^2)=-d_n'(1)d_n(-1)/2 .
\]
Multiplicity one holds for these symmetric irreducible stochastic matrices, or by the sign of \(S_n\) on the orthogonal complement of constants. For completeness the limits of \(d_n\) and their first derivatives on compact \(z\)-sets follow by the finite determinant expansion in principal minors. Each fixed coefficient is a midpoint sum of principal kernel determinants, converging to its limiting Fredholm integral divided by \(k!\). Uniformly bounded kernels give the summable majorant \(|z|^k 16^{2k} k^{k/2}/k!\) (and the derivative majorant on compact sets), by Hadamard's inequality. Repeated cell indices have zero determinant. This also identifies the limiting function \(d(z)\) without needing a trace-norm assertion about \(S_n\).

## Even and odd path kernels

The reflection subspaces of \(S\) on the half interval have kernels \(2w(t)\max(t,u)w(u)\) and \(-2w(t)\min(t,u)w(u)\). Their Fredholm determinants multiply to \(d(z)\), either by the orthogonal block decomposition, or by taking the limit of the even-order finite paired grids where the same decomposition and midpoint convergence hold exactly.

Let \(c_z,s_z\) solve \(f''=2zw^2 f\) with initial data \((1,0)\) and \((0,1)\). Then
\[
 d(z)=[c_z(L)-L c_z'(L)]\,s_z'(L).
\]
Indeed, for ordered \(0<t_1<\cdots<t_k\), the determinant of \((\min(t_i,t_j))\) is \(t_1\prod_{i<k}(t_{i+1}-t_i)\) by triangular row differences. For \(\max\) it is \((-1)^{k-1}t_k\prod_{i<k}(t_{i+1}-t_i)\) by reversing the row and column order and taking differences. Iterating the Volterra equation \(f(t)=f(0)+t f'(0)+2z\int_0^t(t-u)w(u)^2 f(u)\,du\) gives exactly the two ordered Fredholm expansions. In the even case the outer endpoint factor is \(-t_k\), from \(c_z(L)-L c_z'(L)=1-2z\int_0^L u w(u)^2 c_z(u)\,du\).

At \(z=-1\), direct differentiation gives \(s_-(t)=a g'(t)/2,\ c_-(t)=(g(t)-tg'(t))/a\). Thus \(s_-'(L)=a/s,\ c_-(L)=0,\ -L c_-'(L)=1/(2as)\), and \(d(-1)=1/(2s^2)\). At \(z=1\), \(c_+=g/a\) and \(s_+(t)=a g(t)\int_0^t g^{-2}\). With \(v=\partial_z c_z|_{z=1}\), the Wronskian satisfies \((c_+v'-c_+'v)'=2w^2c_+^2=2/a^2\) and vanishes at zero. Hence \(v(L)-L v'(L)=-1/(2as)\). If \(I=\int_0^L g^{-2}\), then \(s_+'(L)=a(2s I+1/s)\) and \(-d'(1)=I+1/(2s^2)\). Substitute \(I=e^{s^2}s^{-1}\int_0^s e^{-v^2}\,dv\) in the finite determinant limit to obtain the claimed formula.

The rational scalar checker uses \(u=s^2\). The defining equation is \(-1+\sum_{j\ge1}u^j/(j!(2j-1))=0\), while the denominator in the displayed expression for the squared limit is \(1+\sum_{j\ge1}2^ju^j/(2j-1)!!\). For the second identity one may differentiate \(e^{s^2}\int_0^s e^{-v^2}dv\), whose derivative is one plus twice \(s\) times the function. All coefficients in both positive series are enclosed by 36 rational terms and a geometric tail. The broader determinant approximation for doubly stochastic matrices is classical; compare Peter McCullagh, J. Stat. Comput. Simul. 84 (2014), 404–414, DOI 10.1080/00949655.2012.712122. The path-kernel reduction and the bracket above are evaluated directly here.
