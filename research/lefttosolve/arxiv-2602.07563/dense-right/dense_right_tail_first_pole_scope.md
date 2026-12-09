# The balanced first-pole cap includes the natural circle away from the pole

BALANCED_FIXED_ASPECT_FIRST_POLE_CAP.md (Git blob d6e7cfb9033479b3d021e1e8cffc57985026e2e7) proves an eventual rank-independent physical cap on every compact set \(\tau=k/n\in(0,1)\) for \(m=n\). UNIFORM_NONSATURATED_FIRST_POLE_CAP.md (9992d3f9a76e89c8fded8b7506fc6c3201fcaf32) proves the all-rank version for \(\min(m,n)\ge(1+\epsilon)k\). Both sources state their cap inside \(|u|<1\), and neither gives a numerical width. The balanced fixed-coupling cap includes \(n=2k\), independently of the older Mellin results whose stated radii shrink.

The balanced proof also directly gives the following closed half-cap version, with a possibly smaller fixed width. Take any \(\tau=k/n\in[\tau_0,\tau_1]\Subset(0,1)\). There are \(a>0\) and \(k_0\) depending only on these two endpoints such that the natural numerator is nonzero on
\[
 \Re(1-u)\ge0,\qquad |1-u|\le a,\qquad m=n,\quad k\ge k_0.
\]
This supplements the original fixed cap at its circle boundary. Where \(\Re u<1\), the physical expectation is finite and nonzero; points on \(\Re u=1\) concern the rational function, with the numerator understood at the real first pole.

To see the spectral hypothesis, write \(\beta=1-\tau,\ \delta=1-u,\ t=k\delta/(\beta-\delta)\). Then
\[
 \Re\delta\ge0\quad\Longleftrightarrow\quad k\Re t+|t|^2\ge0.
\]
The balanced source starts its saddle at large \(|t|\) using \(|t|/k\) sufficiently small and \(|\arg t|\le\pi/2+1/16\). The cap in this note satisfies \(|t|/k\le a/(\beta-a)\) and \(|\arg t|\le\pi/2+\arcsin(a/\beta)\); choose \(a\) small uniformly. Every estimate on its exact Mellin integrand and deformed two-ray contour therefore still holds. Equality beyond the open physical disk follows by the same analytic continuation from positive real \(t\), on a ray where the integral decays. There are no negative-real beta poles at the large \(t\) under consideration. For bounded \(|t|\le T_0\), the preceding identity gives \(\Re t\ge-T_0^2/k\), so its original compact-aspect Mellin limit applies also at \(t=0\). There the normalized transform is defined by continuation, precisely as in BALANCED_FIRST_POLE_MELLIN_LIMIT.md (894e160c1799f57f7233c2f9b9caa9e52012c64d).

For the natural numerator, the normalized transform \(R_k=F/(H_0z_0^k)\) is nonzero on this range by the preceding two regimes. The explicit \(z_0=u/(\beta-\delta)\) stays finite and nonzero. The \(d=0\) factors are already removed by \(H_0\). All unused natural pivots have the form \(1-c_{s,d}u\) with \(1\le d<s\le k\) and \(0<c_{s,d}<1\), since \(n>k\) and \(m>k\); use \(c_{s,d}=mn(s-d)/[k(n-k+s)(m-d)]\) or compare the factors \(1-d/s<1-d/m\) and \(ns/[k(n-k+s)]\le1\). In \(\Re u\le1\) their real parts are strictly positive. This proves the numerator assertion, including the first pole itself.

The proof above yields some positive width on the radius of the original natural disk. A finite collection of computed physical patches whose nearest endpoint is a known positive distance from \(u=1\) does not certify overlap with this cap unless a numerical lower bound on the cap width or an independent covering of the intervening distances is also supplied.
