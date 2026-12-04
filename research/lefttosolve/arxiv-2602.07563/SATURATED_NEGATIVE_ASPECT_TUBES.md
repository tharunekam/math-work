# Negative-real tubes for saturated rectangles with an aspect surplus

Let \(F(z)\) be the physical exponential transform of the minimum size-\(k\) matching on the \(k\times n\) unit-rate exponential board, and put \(u=z/n\). Fix \(r>1\) and \(a>0\) with
\[
            2a(r-1+ar)<r(1+a)(r-1).                                   \tag{1}
\]
There exists \(\eta(r,a)>0\) such that for all integers \(n\ge rk,\ k\ge2\), all \(0<A\le a\), and all \(|u+A|\le\eta(r,a)A\), the transform is nonzero. In particular this gives a uniform complex neighborhood of the full closed negative physical radius \([-1,0]\) for every fixed lower aspect \(r>(3+\sqrt5)/2\). For the lower aspect \(r=2\) it gives every segment \([-a,0]\) with \(a<1/\sqrt2\). The origin in these neighborhood statements is supplied by the existing uniform origin disk.

Two explicit choices are
\[
       (r,a,\eta)=(8/3,1,10^{-5}),\qquad (2,7/10,10^{-5}).              \tag{2}
\]
These are saturated-board results. The square and the general physical disk remain open outside previously established regions.

## Endpoint partition

Write \(d=n-k, w_l=n/(d+l), K_l=(1-uw_l)^{-1}\) and \(q_l=(k-l)K_l\). Each label \(i\in[k]\) selects an endpoint \(i\le J_i\le k\). Set \(b_i(u)=K_i/K_k\); its bare endpoint masses are \(p_i^u(i)=b_i(u)\) and \(p_i^u(j)=b_j(u)-b_{j-1}(u)\) for \(j>i\). At \(u=-A\) write \(p_i,b_i,q_l^0\) for these positive reference quantities (the last label is deterministically empty). For \(S\subseteq[k]\) and backgrounds \(\nu_l\ge0\), let
\[
 Z_S(\nu)=\sum_{(J_i)_{i\in S}}\prod_{i\in S}p_i^u(J_i)
         \prod_{l<k}(q_l+\nu_l+N_l)^{-1},\quad
 N_l=\#\{i\in S:i\le l<J_i\}.
\]
The saturated physical conditioning identity is \(F(z)=K_k^k(\prod_{l<k}q_l)Z_{[k]}(0)\). For completeness, the independent stage horizons are \(T_l\sim\mathrm{Exp}(k-l)\) for \(l<k\); the last horizon gives the deterministic factor \(K_k\). The normalized one-label conditional transform is \(b_i(u)+\sum_{j>i}p_i^u(j)\exp[-\sum_{l=i}^{j-1}(1-uw_l)T_l]\). Expanding their product and integrating every stage gives the identity. This is the same physical representation as in SATURATED_NEGATIVE_REAL_TUBE.md.

The elementary identities at reference are
\[
 b_l=\frac{(1+A)(d+l)}{d+l+An},\quad
 1-b_l=\frac{A(k-l)}{d+l+An},\quad
 \frac{l(1-b_l)}{q_l^0}=\frac{Al}{d+l}\le\frac{a}{r}=s_0.
\]
For every label \(b_i\ge b=(1+a)(r-1)/(r-1+ar)>0\): the bound obtained at \(d+i=d\) increases with \(n/k\) and decreases with \(A\). The bare reference probability of \(J_i>l\), for \(i\le l\), equals \(1-b_l\).

Let \(0<\eta\le10^{-5}\) and \(|u+A|\le\eta A\). Uniformly in the dimensions, all relative bare-mass and rate errors have modulus at most \(\delta=10\eta\). Indeed every factor \(1-u,d+j-un\) varies relatively by at most \(\eta\), as does \(-u\). A nonempty mass is \((1-u)(-u)n/[(d+j-un)(d+j-1-un)]\); an empty mass is \((1-u)(d+i)/(d+i-un)\). Expanding the two products and using \((1-\eta)^2\) as a denominator gives error at most \((4\eta+2\eta^2)/(1-\eta)^2<10\eta\). The rate has a single denominator factor. All site denominators have positive real part throughout the perturbation.

## A tail estimate from products of disks

Take constants \(0<E<1\) and \(B>1\) with
\[
   E<\frac b{2-b},\quad L=b-(1-b)E,\quad
   \frac{1+\delta}{1-\delta/L}\le B,\quad
   s=\frac{Bs_0}{1-\delta}<1,\quad
   \frac{1}{(1-\delta)(1-s)}-1\le E .                              \tag{3}
\]
Here \(\delta<L\) is understood. We induct simultaneously on \(|S|\), at every real nonnegative background, that \(Z_S\ne0\), all absolute single-label tails above \(l\ge i\) are at most \(B(1-b_l)\), and every site ratio has the representation
\[
 T_{S,l}(\nu)=Z_S(\nu+\mathbf e_l)/Z_S(\nu)
             = (1-h_l)+h_l x,\qquad
 h_l=(q_l^0+\nu_l+1)^{-1},\quad |x|\le E.                          \tag{4}
\]
For the empty set the partition is a product of nonzero denominators, and the site-ratio verification below applies with \(N_l=0\).

Delete a label \(i\) from a nonempty \(S\) and divide by the deleted partition. The endpoint weights before normalization are \(p_i^u(j)D_j\) with \(D_i=1\); each \(D_{j+1}\) is \(D_j\) times a smaller-system ratio (4), at background shifted on \([i,j\)). Thus
\[
 D_j=c_j+(1-c_j)y_j,\quad |y_j|\le E,\qquad
 c_j=\prod_{l=i}^{j-1}(1-h_l).
\]
In fact each factor is a convex mixture of 1 and a point of the closed \(E\)-disk. Every term containing at least one disk point in the product expansion has modulus at most \(E\), because \(E<1\). The coefficients \(c_j\) decrease and \(c_i=1\). In particular \(|D_j|\le1\).

Fix \(i\le l<k\). For the real reference law \(p_i\) let \(t\) be its mean of \(c_j\) conditional on \(j>l\), and let \(C\) be its unconditioned mean. Removing the empty mass \(b_i\) leaves a law whose mean is at least \(t\), by monotonicity in \(j\). Hence \(C\ge b_i+(1-b_i)t\ge b+(1-b)t\). After taking real parts, the reference normalizer has modulus at least
\[
 d(t)=b-(1-b)E+(1-b)(1+E)t\ge L.
\]
The absolute reference tail mass is at most \((1-b_l)[E+(1-E)t]\). The affine numerator \(E+(1-E)t\) is bounded by \(d(t)\), as seen at \(t=0,1\) using \(E<L\) and equality at 1. The actual normalizer differs from the reference normalizer by at most \(\delta\sum_jp_i(j)|D_j|\le\delta\), whereas the actual absolute tail grows by at most \(1+\delta\). Consequently the normalizer is nonzero and the actual normalized absolute tail is at most
\[
     (1-b_l)(1+\delta)/(1-\delta/L)\le B(1-b_l).
\]
This proves the partition and tail conclusions for the current system. For \(i=k\) deletion has normalizer one and all nonempty tails are vacuous.

## Recovering the site ratios

Freeze any selected endpoints. The remaining labels again have exactly the same partition with the frozen intervals added to the background. Sequential conditioning on \(t\) distinct labels therefore bounds each joint occupancy event in absolute value by \([B(1-b_l)]^t\), with the first single-label absolute tail just proved and subsequent tails at smaller sizes. Summing over ordered tuples gives
\[
   |\mathbb E (N_l)_{\underline t}|\le[Bl(1-b_l)]^t .
\]
Write \(Q=q_l+\nu_l, Q_0=q_l^0+\nu_l\). The one-denominator shift gives \(T=1-g, g=\mathbb E[(Q+1+N_l)^{-1}]\). The finite Newton expansion of the reciprocal function on nonnegative integers gives
\[
 (Q+1)g=1+\sum_{t\ge1}\frac{(-1)^t\mathbb E(N_l)_{\underline t}}
                                        {(Q+2)^{\overline t}} .
\]
All factors in this rising denominator have modulus at least \((1-\delta)Q_0\), so \(|(Q+1)g-1|\le s/(1-s)\). Also \(|(Q_0+1)/(Q+1)-1|\le\delta/(1-\delta)\). Combining gives \(|(Q_0+1)g-1|\le 1/[(1-\delta)(1-s)]-1\le E\). This is precisely (4) and finishes the induction. All physical prefactors are nonzero.

## Constants

Condition (1) says \(2s_0<b\). In particular \(s_0<1/2\) and \(s_0/(1-s_0)<b/(2-b)\). Choose \(E\) strictly between these bounds, then \(B>1\) close enough to 1 and finally \(\delta>0\) small enough for (3), using strict continuity. At \(a=1\) condition (1) reduces to \((r-1)^2>r\), while at \(r=2\) it reduces to \(2a^2<1\).

For both examples (2) take \(\delta=10^{-4}, B=1001/1000\). For \(r=8/3,a=1\) we have \(s_0=3/8, b=10/13\), and may take \(E=61/100\). For \(r=2,a=7/10\), use \(s_0=7/20, b=17/24, E=109/200\). Substitution in (3) gives strict inequalities in each case. The standalone checker check_saturated_negative_aspect_tubes.py verifies those rational inequalities.
