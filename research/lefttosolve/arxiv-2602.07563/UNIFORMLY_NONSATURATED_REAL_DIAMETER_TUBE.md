# A tube along the full real diameter for all uniformly nonsaturated boards

For every \(\epsilon>0\) there exists \(c_\epsilon>0\) such that the physical moment transform \(F_k(u)=\mathbb E\exp((mn/k)uC_{k,m,n})\) satisfies
\[
  |u|<1,\quad |\Im u|\le c_\epsilon/\sqrt{k},\quad m,n\ge(1+\epsilon)k
          \quad\Longrightarrow\quad F_k(u)\ne0 .
\]
In particular the shorter dimension may have any positive fixed surplus fraction. The [rank-independent strip for \(m,n\ge2k\)](RECTANGULAR_REAL_DIAMETER_STRIP.md) gives a stronger width in its range. The result proved here extends to every positive surplus fraction. Its central new estimate on compact positive real intervals uses convexity on a cube of arbitrary fixed side length.

## An elementary variance inequality on a box

Suppose a probability on \([0,T]^d\) has density proportional to \(e^{-V}\), with \(V\) convex and \(L\)-Lipschitz in each separate coordinate. There is a finite \(G(T,L)\) independent of \(d\) such that
\[
                  \operatorname{Var} f \le G(T,L)\mathbb E|\nabla f|^2 .
\]
To prove it choose a symmetric function \(g\) on \([0,T]\) vanishing at the endpoints, positive in the interior, with \(g'(T/2)=0\) and \(g''+L|g'|=-2\). On the right half its derivative is \(-2(e^{L(x-T/2)}-1)/L\), interpreted by continuity at \(L=0\). Integrate back from \(g(T)=0\) and reflect. Thus \(G(T,L)=\sup g\) stays bounded on compact ranges of \(T,L\). In each coordinate set \(dx/dz=\sqrt{g(x)}\). The new interval is bounded since \(g\) vanishes linearly at its ends. With map \(x=\phi(z)\), \(\phi''=g'/2\) and \((-\log\phi')''=-g''/2+(g')^2/(4g)\). The transformed potential \(V(\phi(z))-\sum_i\log\phi'(z_i)\) has Hessian at least the identity: its \(V\)-Hessian congruence is nonnegative and each remaining diagonal is at least \((-g''-L|g'|)/2=1\). Brascamp–Lieb on convex interval products gives the assertion since the transformed squared gradient is \(\sum_i g(x_i)|\partial_i f|^2\). One can first restrict to nested compact subboxes, use the strong log-concavity variance inequality there, and exhaust the transformed open box. Global convex Lipschitz extensions can be convolved for nonsmooth input. In general such an extension is the supremum of supporting affine functions with the interior coordinate slope bounds. The smooth potentials converge uniformly on the box and keep the same bounds. Lipschitz observables follow by approximation.

## The physical positive real integral

It suffices initially to consider \(k\ge2\), dimension ratios in any fixed compact subset of \((1,\infty)^2\), and \(x=\Re u\) in a compact subinterval of \((0,1)\). All constants below are uniform over these sets and independent of \(k\). Put \(h=k/(n-k),\ \tau=k/m,\ \lambda=\tau h,\ v=(1+h)x\). Use the [rectangular integral](DENSE_NEARBY_RECTANGLES_PHYSICAL_LEFT.md). With scalar cutoff \(T>0,\ U_i\in[0,T]\) and \(V_j\ge0\), its real integrand, up to positive constants and the factor \(v^k\), is
\[
  e^{-kT}\exp\big\{(v-h)\sum_i U_i-v\sum_jV_j+\sum_j R_j(U,V_j)\big\},
 \qquad R_j=\tau\min(U_j,V_j)+\frac{\lambda}{k}\sum_i\min(U_i,U_j,V_j).
\]
Write \(D=\sum_j(V_j-U_j)\). The second derivative of \(\log F_k\) in \(x\) is \((1+h)^2(\operatorname{Var}D-k/v^2)\). Equivalently at fixed real \(x\) the complex perturbation of this integral is the characteristic function of \(D\), multiplied by a nonzero explicit power. We prove \(\operatorname{Var}D\le Ck\).

For \(T\) in a fixed compact interval \([a,A]\subset(0,\infty)\), integrate out all \(V_j\). The \(U\) marginal is log-concave by Prékopa and has uniform separate log-Lipschitz constants. In fact changing \(U_l\) changes \(R_j\) at rate at most \((\tau+\lambda){\bf1}_{j=l}+\lambda/k\), and the exterior in \(U\) has fixed coordinate slope. Given \(U\), the \(V_j\) are independent. The part of \(V_j\) above \(T\), conditional on exceeding \(T\), is \(T+\mathrm{Exp}(v)\). Hence all conditional second moments are uniformly bounded on this compact interval. The conditional densities are uniformly bounded as well: \(0\le R_j\le(\tau+\lambda)A\) and their unnormalized exponential baseline integrates to \(1/v\).

Write \(U=Ts\) on the unit cube, \(s_{ij}=\min(s_i,s_j)\), \(\bar D(s,T)=\mathbb E[D\mid U=Ts,T]\). Derivatives of individual conditional means of \(V_j\) in \(s_l\) are covariances with \(\partial_{s_l}R_j\), whose modulus is at most a constant times \({\bf1}_{l=j}+1/k\). It follows that \(\bar D\) has coordinate Lipschitz bound \(C\). By the box inequality on the scaled cube, \(\operatorname{Var}(\bar D\mid T)\le Ck\). Adding the conditional \(V\)-variance proves \(\operatorname{Var}(D\mid T)\le Ck\).

## Moving the cutoff

We also need \(|\partial_T\mathbb E[D\mid T]|\le Ck\) on \([a,A]\). The derivative of \(\bar D(s,T)\) at fixed \(s\) has modulus \(Ck\), since \(|\partial_T R_j|\le\tau+\lambda\), the conditional first moments are bounded, and \(\sum_i s_i\le k\). The marginal score of the scaled unit-cube density, before normalization, is
\[
 B_T=\frac{k}{T}+(v-h)\sum_i s_i+
 \sum_j\left[\tau s_j P_j(Ts_j)+\frac{\lambda}{k}\sum_i s_{ij}P_j(Ts_{ij})\right],
 \qquad P_j(b)=\Pr(V_j>b\mid U=Ts,T).
\]
This score has separate Lipschitz bound \(C\) uniformly in \(k\). Indeed, at a fixed threshold the derivative of \(P_j\) in \(s_l\) is the covariance of an indicator with \(\partial_{s_l}R_j\), of size \(O({\bf1}_{l=j}+1/k)\). Moving the threshold adds at most a uniform density bound times \(T({\bf1}_{l=i}+{\bf1}_{l=j})\) for \(Ts_{ij}\), and \(T{\bf1}_{l=j}\) for \(Ts_j\). The factors \(s_j,s_{ij}\) have the same coordinate incidences and lie in \([0,1]\). Summing with the displayed weights costs \(O(1)\). These estimates can also be read as difference quotients across a tie of the minima; bounded slopes yield the same global Lipschitz constants. The box inequality gives \(\operatorname{Var}(B_T\mid T)\le Ck\). Differentiating the conditional expectation on the fixed cube adds \(\operatorname{Cov}(\bar D,B_T\mid T)\) to the mean of its explicit derivative. Cauchy–Schwarz bounds this covariance by \(Ck\). This proves the required Lipschitz estimate without a small-interaction restriction on \(T\).

The scalar partition is strongly log-concave with curvature at least \(c(a,A)k\) on \([a,A]\). Apply the [quantitative cube Prékopa argument](DENSE_INTERIOR_VARIANCE_TUBE.md) to the same log-concave \(U\)-integrand before imposing its box cutoff. Its separate log-Lipschitz constants are bounded independently of \(T,k\), since \(T\) enters solely through the domain \(U\in[0,T]^k\). The additional factor \(e^{-kT}\) is log-linear. Consequently the law of \(T\) restricted to \([a,A]\) has variance at most \(C/k\). The Lipschitz mean estimate and the variance bound given \(T\) now give \(\operatorname{Var}(D\mid T\in[a,A])\le Ck\).

We can choose this compact interval with exponentially small complement, including a fixed polynomial weight in \(T\). For the upper bound use the [rectangular complementary integral estimate](DENSE_NEARBY_RECTANGLES_RIGHT_SEGMENT.md) on the positive real direction: \(v^k\) times the unnormalized scalar weight is bounded by
\[
 \big[T(1+(\tau+\lambda)T)e^{-\gamma T}\big]^k,\qquad
 \gamma=1-\max(0,v-h,\tau+\lambda-h)>0 .
\]
Here \(v-h<1\) since \(x<1\), and \(\tau+\lambda-h=\tau-(1-\tau)h<1\). The minimum of \(\gamma\) on the compact parameter set is positive. For a lower bound at \(1\le T\le 2\), drop the nonnegative interaction, integrate the \(V\)-exponentials, and bound \((v-h)\sum U_i\) below by \(-2k|v-h|\). This supplies a lower bound \(c_0^k\) on the scalar weight after the same \(v^k\) normalization. Taking \(a\) small and \(A\) large therefore bounds each normalized outer tail, with weight \((1+T)^2\), by \(O(e^{-ck})\). Outside the compact interval \(\mathbb E[D^2\mid T]\le Ck^2(1+T)^2\) by the conditional exponential excess. Restoring the tails changes the variance bound by at most \(O(k^2e^{-ck})\). This proves \(\operatorname{Var}D\le Ck\). Centering the characteristic function now gives nonvanishing on \(|\Im u|\le c/\sqrt k\) through the entire compact positive real interval.

## Joining the diameter

For \(m,n\ge(1+\epsilon)k\) the [uniform linear long-side theorem](UNIFORM_NONSATURATED_LINEAR_DISK.md) already covers the full disk if the longer side is at least \(C_\epsilon k\). All remaining ratios lie in a compact subset of \((1,\infty)^2\). The [finite origin disk](FINITE_HORIZON_INVERSE_LOG_DISK.md) has a fixed positive radius there, and the [first-pole cap](UNIFORM_NONSATURATED_FIRST_POLE_CAP.md) has a fixed positive radius for these boards inside the unit disk. Leave a strictly positive overlap with each of these two disks when selecting the compact positive real interval above. On the negative part bounded away from zero the [original optimal-cone variance bound](ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md) in normalized coordinates is at most \(k/(k/(mn)-x)^2\), uniformly \(O(k)\) along this part of \([-1,0)\). Centering again gives the indicated tube. The origin disk covers the overlap with this negative segment. Shrinking \(c_\epsilon\) accounts for the vertical distance at every overlap and yields the full assertion. Rank one is the unit exponential transform.
