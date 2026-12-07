# A single limiting zero at the square board's first pole

Let \(P_k(u)\) be the square matching numerator with normalized parameter \(u=z/k\), and let \(r_k\) be its first positive real zero. Then
\[
 \lim_{k\to\infty} k(k-2)(r_k-1)
 =\lim_{k\to\infty} k^2(r_k-1)
 =c_*,\qquad 0.75633526231961086008<c_*<0.75633526231961086011.
\]
For every sufficiently large \(k\), \(r_k\) is a simple zero and is the **only complex numerator zero** in the closed disk \(|u-1|\le 1/[k(k-2)]\). In particular its distance to 1 is the distance of the closest complex zero to 1. The disk is centered on the first pole; control of the entire conjectured disk centered at zero remains open.

The prior W08 queue recurrence and W24 square terminal formula give the starting transform. SQUARE_FIRST_ZERO.md establishes a positive intervening numerator zero at every \(k\ge3\), its all-rank \(\Theta(k^{-2})\) distance and the exact second-pole residue. The root review's TWO_SIDED_SQUARE_CAP.md further gives the finite-size lower bound \(r_k-1>5/[14k(k-1)]\) using a weighted majorant. The argument here determines the limiting constant and the local complex zero count.

## An analytic family with a common bound

Set \(t=k(k-2)(u-1)\), \(s=k-i\), and \(p^{(k)}_{s,d}=P_{k-s,d}\) in the notation of SQUARE_FIRST_ZERO.md. Put \(p^{(k)}_{s,0}=1\), and use zero outside \(d\le k-s\). For \(d\ge1,\ 1\le s\le k-1\), write
\[
 A^{(k)}_{s,d}p^{(k)}_{s,d}=-t(p^{(k)}_{s+1,d}+b^{(k)}_{s,d}p^{(k)}_{s,d-1}),
\quad A^{(k)}_{s,d}=\frac{ds(k-2)}{k-s}-\left(1-\frac d{k-s}\right)t,\quad
 b^{(k)}_{s,d}=\frac{k-s-d+1}{k}.
\]
Take \(R=6/5\). On \(|t|\le R\),
\[
 |A^{(k)}_{s,d}|\ge sd-R,
\]
since the difference between the reverse-triangle lower bound and the right side is \(d[s(s-2)+R]/(k-s)\ge0\). For \(s\ge2\) induction in decreasing \(s\), increasing \(d\) yields the uniform bound
\[
 |p^{(k)}_{s,d}|\le q_{s,d}=\frac{(6/(s-1))^d}{d!}.
\]
Indeed \(0\le b^{(k)}_{s,d}\le1\). The sum of the two predecessor ratios is at most
\[
 ((s-1)/s)^d+d(s-1)/6\le sd/R-1.
\]
At \(s=2,d=1\) it is equality. When \(sd\ge3\), replacing the first term by one suffices because \(4sd+d\ge12\). The zero exterior and \(d=0\) boundary initiate the induction.

For the final row put \(h^{(k)}_d=(1-t)p^{(k)}_{1,d}\), with \(h^{(k)}_0=1-t\). At \(d=1\), \(A^{(k)}_{1,1}=(1-t)(k-2)/(k-1)\), giving an analytic continuation
\[
 h^{(k)}_1=-t\,\frac{k-1}{k-2}(p^{(k)}_{2,1}+b^{(k)}_{1,1}).
\]
Its modulus is below 17. We claim \(|h^{(k)}_d|\le 8\cdot6^d/d!\). The claim holds through \(d=1\). For \(d\ge2\), divide the bounds on \((1-t)p^{(k)}_{2,d}\) and \(b^{(k)}_{1,d}h^{(k)}_{d-1}\) by \(8\cdot6^d/d!\). Their sum is at most \(11/40+d/6\le 5d/6-1\). The lower bound on \(A\) proves the induction. Hence
\[
 H_k(t)=\sum_{d=0}^{k-1}h^{(k)}_d
\]
is holomorphic on a neighborhood of \(|t|\le R\) and satisfies \(|H_k|\le8e^6<8\cdot3^6=5832\), independently of \(k\). We have \(H_k(0)=1\); the simple-pole residue gives
\[
 H_k(1)=-\frac{k-1}{k-2}\left(\frac{k-2}{k}\right)^{k-2}\longrightarrow -e^{-2}.
\]

## The limiting Taylor series

For fixed \(s,d,r\), \([t^r]p^{(k)}_{s,d}\) has a limit \(p_{s,d,r}\). The boundary is \(p_{s,0,r}=\mathbf 1_{r=0}\). For \(d>0\), \(p_{s,d,0}=0\) and
\[
 sd\,p_{s,d,r}=p_{s,d,r-1}-p_{s+1,d,r-1}-p_{s,d-1,r-1}\quad(r\ge1).
\]
Indeed every finite-size Taylor coefficient follows the displayed \(A^{(k)}\) recurrence at the lower Taylor order, so fixed \(r\) requires only a finite set of \(s,d\) independent of \(k\). On this set the constant denominator tends to \(sd\), the coefficient of \(-t\) tends to one, and \(b^{(k)}\to1\). Induction also gives \([t^r]p^{(k)}_{s,d}=p_{s,d,r}=0\) when \(d>r\), interpreted separately as vanishing of both quantities. Thus with \(S_j=\sum_{d=0}^j p_{1,d,j}\) and \(S_{-1}=0\), the limits of \([t^j]H_k\) are \(a_j=S_j-S_{j-1}\).

Cauchy's estimate gives \(|[t^j]H_k|\le 5832 R^{-j}\). Coefficientwise convergence, the same geometric majorant, and the summable first-derivative majorant on \(|t|\le1\) show that \(H_k\to H=\sum_j a_jt^j\) and \(H'_k\to H'\) **uniformly on the closed unit disk**. In particular \(H(0)=1\) and \(H(1)=-e^{-2}\).

## A certificate on the entire complex disk

The first four exact coefficients of \(H\) are \(1,-2,1,-7/48\). For example the three nonzero \(d\)-terms at \(r=3,s=1\) are \(-5/12,7/16,-1/6\); the sums \(S_0,S_1,S_2\) are \(1,-1,0\). On \(|t|=1\), the real part of the derivative of this cubic is
\[
 -25/16+2x-(7/8)x^2,\qquad x=\Re t .
\]
It increases on \([-1,1]\), so it is at most \(-7/16\). The same upper bound holds inside by the maximum principle.

The independent finite computation in check_limiting_root.py uses only Python integer and rational arithmetic for every inequality. Multiplying coefficients by \(2^{256}\), the three-term recurrence gives lower and upper endpoints by outward integer division by \(sd>0\). Compute through \(N=165\). It certifies
\[
 \sum_{j=4}^{165}j|a_j|<61/1000 .
\]
For \(x=1/R=5/6\), Cauchy's bound for the remaining derivative tail is
\[
 5832\,x^{166}\left(\frac{166}{1-x}+\frac{x}{(1-x)^2}\right)<10^{-6}.
\]
Consequently \(\Re H'(t)<-3/8\) on \(|t|\le1\). A separate degree-164 real Bernstein calculation gives \(H'(t)<-2/5\) for real \(0\le t\le1\).
The strict derivative bound and opposite endpoint signs give a unique real root \(c_*\). To evaluate its position, the script bounds the accumulated Taylor interval error directly at each rational bisection point \(y\), and adds the geometric tail \(5832(y/R)^{166}/(1-y/R)\). The two final exact endpoints are
\[
 \frac{27903846035863681545}{36893488147419103232}<c_*<
 \frac{13951923017931840773}{18446744073709551616}.
\]

## Transfer of the complex zero count

Uniform convergence of the derivatives implies \(\Re H'_k<0\) on the entire closed unit disk for all sufficiently large \(k\). An analytic function with that derivative bound is injective there: for any two distinct points its difference quotient is the integral of its derivative along the line segment, with strictly negative real part. As \(H_k\) is real on the real axis and has opposite signs at its endpoints, it has exactly one complex zero in the disk and that zero is real and simple. The real zeros converge to \(c_*\) by uniform convergence and strict monotonicity of \(H\).

The factors used to strip the first and second poles are nonzero away from \(t=0,1\). At those points the recurrence numerator is nonzero by the first and second pole-coefficient computations, with the same multiplicities as its denominator. All its other possible poles have real \(t>1\). Hence the zeros counted by \(H_k\) are exactly the numerator zeros in this disk. The first positive real numerator zero is that zero converted back to \(u=1+t/[k(k-2)]\), which proves the stated limit and uniqueness near the pole.
