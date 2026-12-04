# A full-disk linear threshold on both equal sides

There is an absolute \(C\) such that, for every integer balanced board
\[
                    m=n\ge Ck,\qquad k\ge2,
\]
the literal physical matching transform is nonzero everywhere on \(|u|<1\), \(u=kz/(mn)\). No separation between the two board dimensions is assumed. The result concerns the entire open disk on this class of genuinely comparable boards.

Write \(\tau=k/n,\ \beta=1-\tau,\ \delta=1-u,\ t=k\delta/(\beta-\delta)\), and let \(R_k=F/(H_0z_0^k)\) be the [balanced physical normalization](BALANCED_FIRST_POLE_MELLIN_LIMIT.md). At real \(t>0\) within its range,
\[
      \mathrm B(t,k)R_k(t)=\int_0^\infty e^{-t y}G(y,t)\,dy.                 \tag{1}
\]
We use the [exact complex conditional-integrand bound](BALANCED_HOLOMORPHIC_CUTOFF.md), retaining every physical price. Write \(c,C\) for absolute constants that can change between bounds. Conjugation permits \(\Im t\ge0\).

## The nonlocal saddle

Take sufficiently small absolute \(\tau_*,\delta_*>0\). On \(|u|<1,\ |\delta|\le\delta_*,\ \tau\le\tau_*\), we have \(|t|/k\le C\delta_*\) and
\[
  \Re t>-\frac{(1+\tau)|t|^2}{2k},\qquad
                      0\le\theta=\arg t\le\pi/2+1/16.
\]
The first inequality follows by \(u=(k+\tau t)/(k+t)\). We first treat \(|t|\) above a sufficiently large absolute \(T_0\).

For \(\Re y\ge Y_0,\ |\arg y|\le\pi/3\), use \(G=\exp[-k e^{-y}D(y)]\) and
\[
 D(y)=(1-1/k)(1+dy)+d/k+
             O\big(\tau^2(1+|y|)+(1+\tau|y|)^2e^{-\Re y}\big),
 \qquad d=1-q=\tau(1+t/k)/(1+\tau t/k).
\]
On the smaller sector \(|\arg y|\le 0.95\) radians, \(\Re y\) large, \(D\) has positive real part comparable to \(1+\tau |y|\), and \(|D^{(j)}(y)|\le C_j(1+\tau |y|)/(\Re y)^j\) for \(1\le j\le3\). Indeed \(|d/\tau-1|\le C\delta_*\); the error is a small relative fraction by first decreasing \(\tau_*\) and increasing \(Y_0\). Take Cauchy disks of radius \(c\Re y\) for the derivative bounds. Let \(U(y)=D(y)-D'(y)\). It too has positive real part comparable to \(1+\tau|y|\) and \(|(\log U)'|\le C/\Re y\). At bounded imaginary part and \(\Re y\) large, both \(D,U\) have argument of magnitude less than \(1/10\), after choosing the constants: the leading term has argument \(O(\delta_*+|\Im y|/\Re y)\), and the relative error is \(O(\tau_*+1/\Re y)\).

Set \(L=\log(k/|t|)\), which can be made larger than any fixed absolute constant by the choice of \(\delta_*\). The equation
\[
 y_*=L-i\theta+\log U(y_*) ,\qquad \Phi(y)=ty+k e^{-y}D(y)                  \tag{2}
\]
has a solution of bounded distance from \(L+\log(1+\tau L)-i\theta\). Use the principal logarithm on a closed disk of a sufficiently large but fixed radius about that point. There \(|U|\asymp1+\tau L\) with absolute constants (take \(L\) large relative to the disk radius), and the argument is bounded; hence (2) maps the disk into itself. Its Lipschitz bound is \(C/L<1/2\). This gives \(\Phi'(y_*)=0\). Write \(Y=\Re y_*\), \(\psi=\arg U(y_*)\), so \(\Im y_*=\psi-\theta,\ |\psi|<1/10\), \(Y\asymp L\). We have
\[
 \Phi''(y_*)=t[1+O(1/Y)],\qquad
 k e^{-Y}=|t|/|U(y_*)|,\qquad |\Phi(y_*)|\le C |t|Y.                       \tag{3}
\]

With \(c_\theta=\tan(\theta/2)\), take the following contour through the saddle. On the outgoing part put \(y=y_*+h,\ h=x-i c_\theta x,\ x\ge0\). On the incoming part put \(h=-x+i\min(c_\theta x,\theta)\), \(0\le x\le Y/2\), traversed from \(Y/2\) to zero. At \(\theta=0\) the two parts are real relative to the saddle. The incoming endpoint has real part \(Y/2\) and imaginary part \(\psi\). Precede it by the real interval \([0,Y/2]\) and a vertical connector to \(Y/2+i\psi\). All points of real part at least \(Y/2\) lie in the smaller sector just used for \(Y\) large, since \(c_\theta\le\tan((\pi/2+1/16)/2)\).

This contour computes the continuation of (1). For \(\Re t>0\) deform by holomorphy in \(|\arg y|<\pi/3\); the closing circular arcs at infinity decay because \(\Re(t y)>0\) throughout the intervening angles and \(G\to1\) there. The same representation extends to \(0\le\theta\le\pi/2+1/16\) by ordinary analytic continuation: locally one can keep the asymptotic ray fixed with \(\Re(t y)>0\), and join overlapping choices by the same arc argument. For example one may first use the fixed ray of argument \(-\pi/4\), which is admissible from positive real \(t\) to the end of the specified sector, and deform it to the displayed contour. The finite part is holomorphic including the regular endpoint \(y=0\). The physical beta factor has no poles or zeros in this large-\(|t|\) sector, since \(\mathrm B(t,k)=(k-1)!/[t(t+1)\cdots(t+k-1)]\).

Here are explicit decay estimates preventing cancellation. In the reference phase \(t[h+e^{-h}-1]\), the outgoing real increment divided by \(|t|\) is
\[
                    g_+(x)=x+e^{-x}\cos(\theta+c_\theta x)-\cos\theta .
\]
For \(0\le x\le2\) its derivative is at least \(1-e^{-x}\), since
\(\cos(\theta+c_\theta x)+c_\theta\sin(\theta+c_\theta x)
=\sqrt{1+c_\theta^2}\cos(\theta/2+c_\theta x)\le1\) on that interval. For \(x\ge2\), \(g_+(x)\ge x-1-e^{-x}\). On the incoming line before its horizontal portion the corresponding expression is \(-x+e^x\cos(\theta-c_\theta x)-\cos\theta\). Its derivative is at least \(e^x-1\), since \(|\theta/2-c_\theta x|\le\theta/2\). On the horizontal portion its derivative is \(e^x-\cos\theta\). These assertions at \(\theta=0\) follow directly from \(h=\pm x\).

For bounded \(h\), the difference between the true increment and this reference increment is
\[
 t\left[e^{-h}(D(y_*+h)/U(y_*)-1)-(D(y_*)/U(y_*)-1)\right].
\]
It and its first derivative vanish at zero, and its second derivative on any fixed disk is \(O(|t|/Y)\) with constant depending on the disk. Thus on each fixed bounded portion the true increment has real part at least \(c|t|\min(x^2,x)\) when \(Y\) is sufficiently large. On the rest of the outgoing ray \(|D(y_*+h)/U(y_*)|\le C(1+x/Y)\), giving a lower bound \(|t|[x-C-Ce^{-x}(1+x/Y)]\). On the remaining incoming horizontal portion \(y=Y-x+i\psi\), \(x\le Y/2\); \(D(y)/U(y_*)\) has real part bounded below by a positive constant because the two arguments are small and their moduli comparable. Therefore the true real increment is at least \(|t|[ce^x-C(1+x)]\) for large \(x\). Choose an absolute cutoff for these last two estimates first, then make \(Y\) sufficiently large for the compact portion. On the original real segment and the short vertical connector, both contributions relative to \(e^{-\Phi(y_*)}\) are at most
\[
           (Y+1)\exp[C|t|Y-c k e^{-Y/2}].
\]
For the real part of the path use \(|G(y)|\le(1-e^{-y})^{k-1}\); for the connector use the positive real part of \(e^{-i\Im y}D(y)\). By (3), \(k e^{-Y/2}\ge c |t|e^{Y/2}/(1+\tau Y)\), so these contributions are exponentially small in \(|t|\).

Near the saddle the two contour segments are the same line, parameterized by signed \(x\) with \(h=(1-i c_\theta)x\). Its quadratic coefficient \(\lambda=(1-i c_\theta)^2\Phi''(y_*)\) has \(\Re\lambda\ge c|t|\), \(|\lambda|\le C|t|\). Its cubic remainder on \(|x|\le1/2\) is \(O(|t|\,|x|^3)\), by the derivative bounds. The absolute error between the true local exponential and its Gaussian integrates to \(O(|t|^{-1})\): use the difference-of-exponentials inequality along the segment between the two phases, both having real part at least \(c|t|x^2\), and integrate \(C|t||x|^3 e^{-c|t|x^2}\). The preceding decay bounds make the other contributions exponentially small on this scale. Hence the full integral divided by \(e^{-\Phi(y_*)}\) is
\[
                       (1-i c_\theta)\sqrt{2\pi/\lambda}
                                       +O(|t|^{-1}).
\]
The Gaussian term has modulus at least \(c/\sqrt{|t|}\), with absolute constants. Choosing \(T_0\) large proves nonvanishing for all \(|t|\ge T_0\) in the fixed physical cap.

## Bounded \(t\) uniformly up to the infinite-aspect boundary

The compact balanced Mellin proof also covers \(\tau\downarrow0\) after rescaling by \(P=1+(\tau/\beta)\log k\): for \(|t|\le T_0,\ \Re t\ge-1/4\) and \(0<\tau\le\tau_*\),
\[
                            P^t R_k(t)\longrightarrow1                      \tag{4}
\]
uniformly. Here are details at that boundary. Set \(x=s/(kP)\), \(T=\log(1/x)\), and denote \((1-x)^{k-1}\mathbb E_x[q^N e^{-\alpha J_k}]\) by \(G_k(s,t)\), zero for \(s\ge kP\). If a sequence of aspects tends to a positive limit, the compact-aspect calculation at this new scaling gives \(G_k(s,t)\to e^{-s}\) for fixed positive \(s\), since \(P\sim(\tau/\beta)\log k\). If \(\tau\to0\), \(|\alpha|\mathbb E J_k\le C\tau^2 kxT/(1-x)=o(1)\), and \(1-q=\tau(1+O(1/k))\) on the bounded \(t\)-set. The exact marked binomial factor, times \((1-x)^{k-1}\), is
\[
  (1-x)^{k-1}(1-(1-q)x)
       \left[1-(1-q)x T/(1-x)\right]^{k-1}.
\]
Its logarithm is \(-s[1+\tau\log(kP/s)]/P+o(1)=-s+o(1)\), since \(\tau\to0,\ P=1+(\tau/\beta)\log k,\ \tau\log P/P=o(1)\). The quadratic Taylor remainders tend to zero since both single-label arguments are \(O_s(1/k)\). This proves the same pointwise limit.

Uniformly for \(0<s\le1\), \(|G_k(s,t)-1|\le C s[1+|\log s|]\): the three losses are at most \(kx,\ |1-q|\mathbb E N,\ |\alpha|\mathbb E J_k\), and the last two together are at most \(C\tau kx(1+T)/(1-x)\). For \(1\le s\le\sqrt k\), the beta cutoff and \(|q|\le1-c\tau\) give \(|G_k|\le\exp[-c kx(1+\tau T)]\le e^{-c's}\). For \(s>\sqrt k\), use \(P\le C\log k\le C'\log s\) to obtain \(C e^{-c\sqrt s}\) from the beta cutoff alone. The regularized Mellin formula (7) in the compact balanced proof with \(\log k\) replaced by \(P\) now proves (4) by dominated convergence on compact subsets, also at \(t=0\). In the physical cap with \(|t|\le T_0\), the exact physical-sector inequality ensures \(\Re t\ge-1/4\) for all large \(k\). Equation (4) gives nonvanishing there uniformly.

## Union on the full physical disk

First fix the small absolute \(\tau_*\), the large \(T_0\), and the small fixed \(\delta_*\) so that the sector and saddle estimates hold (their upper bounds on \(\tau_*\) and \(\delta_*\) may be decreased at any step). The preceding arguments prove nonvanishing on \(|\delta|\le\delta_*\) for all sufficiently large \(k\), uniformly in \(0<\tau\le\tau_*\). Apply [the complemented interval theorem](COMPLEMENTED_CLUSTER_DISK.md) with its fixed cap \(\delta_*\) and shorter-side surplus lower bound \(n/k\ge2\). Its long-side requirement is \(m\ge C_1 k\) with an absolute \(C_1\), which holds after a further restriction \(\tau\le1/C_1\). For the finitely many ranks below the uniform lower cutoff, the earlier \(m\ge10k^2\) full-disk theorem holds after decreasing \(\tau_*\) once more. This completes the assertion at a single absolute long-side ratio.
