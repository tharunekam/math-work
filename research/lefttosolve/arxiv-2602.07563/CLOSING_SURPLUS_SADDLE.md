# Closing-surplus saddles for the physical rectangle

Set \(\beta=1-k/n,\ \tau=k/m,\ \delta=1-u\), with integer \(m\ge n>k\ge2,\ |u|<1\). Two uniform statements at a linear long-side threshold hold.

* For every finite \(B>0\) there are constants \(C_B,\beta_B>0\) such that \(m\ge C_Bk,\ 0<\beta\le\beta_B\) implies that the original transform has no zero on \(|\delta|\le B\beta\). All physical angles are included.
* For each \(0<\eta<\pi/2\) there are \(C_\eta,\beta_\eta,\delta_\eta>0\) such that \(m\ge C_\eta k,\ 0<\beta\le\beta_\eta\) implies the same on \(|\delta|\le\delta_\eta,\ |\arg\delta|\le\pi/2-\eta\). The cap width here is independent of the surplus.

The first statement extends the [small-multiple cap](SMALL_SURPLUS_PROPORTIONAL_CAP.md) through the entire bounded-ratio transition. The remaining closing-surplus sequences near the pole at a linear long aspect have \(|\delta|/\beta\to\infty\) and approach tangency. The results here do not prove nonvanishing on those sequences.

## Exchangeable U law and the actual weighted cutoff

Use the exact [reverse physical normalization](UNIFORM_NONSATURATED_LINEAR_DISK.md). The U holding rates at \(e\) expiries are \(\lambda_e=(k-e)\delta+\beta e\), the V rate is \(\omega=u-\tau\), the one-site mark is \(1-d\,1_{\{V_i>U_i\}}\), \(d=\tau/u\), and the continuous price is \(\sigma\sum_{i<j} L_{ij}/k\), where \(\sigma=\tau(1-\beta)\) and
\[
 L_{ij}=(\min(U_j,V_j)-U_i)_++(\min(U_i,V_i)-U_j)_+ .
\]
All times in this formula originally run on the positive real line. At real \(0<\delta\ll1\), the unordered U density is \((\prod_{e<k}\lambda_e)/k!\) times \(\exp[-(\delta-\beta)\sum_i U_i-k\beta\max_i U_i]\). This follows by ordering the U events and telescoping their holding exponent. Replace the last exponential by \(\int_{\max U}^\infty k\beta e^{-k\beta T}dT\). After scaling every time by \(\beta\), the full cutoff integral, up to nonzero prefactors, is
\[
 I=\int_0^\infty e^{-ks}G(s)\,ds,\qquad
 G(s)=\int_{[0,s]^k}\prod_i e^{-(\xi-1)U_i}dU_i\
   {\mathbb E}_{\rho}\left[\prod_i(1-d1_{\{V_i>U_i\}})
                       \prod_{i<j}e^{-\gamma L_{ij}/k}\right],                 \tag{1}
\]
where \(\xi=\delta/\beta,\ \rho=\omega/\beta,\ \gamma=\sigma/\beta\). Each V density is \(\rho e^{-\rho V}dV\). These are identities at complex physical \(\delta\) in the cap by continuation: \(\Re\delta>0,\Re\omega>0\), and the U integral against the common cutoff is absolutely integrable for each such parameter. The prefactors include \(\prod\lambda_e\), which has positive-real-part factors there. The normalized reverse factor and its original \(H_0 (u/\omega)^k\) multiplier are both regular in the open cap. Rotating all individual times onto a common ray uses the same real-coordinate order comparisons on that ray, multiplying each pair length by its complex direction. The nested integrals (or the compact V integral with its infinity atom \(e^{-\rho s}\)) give holomorphy in \(s\), and real-ray equality determines the continuation.

## The unperturbed saddle for every physical angle

Let \(f_\xi(s)=(e^{-s}-e^{-\xi s})/(\xi-1)\), continuously \(s e^{-s}\) at \(\xi=1\). Put \(s_*=\log\xi/(\xi-1)\) on the principal branch. Both \(s_*\) and \(\xi s_*\) have positive real part for \(\xi\ne0,\ \Re\xi\ge0\), by the integral of \(1/[1+t(\xi-1)]\) over \([0,1]\), and its reciprocal-parameter analogue. On the ray \(s=vs_*,\ 0\le v<\infty\), the absolute value of \(f_\xi(s)\) has its unique global maximum at \(v=1\); its logarithmic second derivative has strictly negative real part there.

Indeed \(f_{1/\xi}(\xi s)=\xi f_\xi(s)\), with transformed saddle \(\xi s_*\). Conjugating as well, assume \(D=\log \xi=A+i\phi,\ A\ge0,\ 0\le\phi\le\pi/2\). The derivative of \(\log|f_\xi(vs_*)|\) is \(\Re H(v)-\Re s_*\), where \(H=D/(e^{vD}-1),\ H(1)=s_*\). For \(0<v\phi\le\pi\),
\[
 \Im H=\frac{\phi\sinh(vA)-A\sin(v\phi)}{2(\cosh vA-\cos v\phi)}-\frac{\phi}{2}
                  \ \in[-\phi/2,0].
\]
The lower inequality follows from \(\sinh x/x\ge1\ge \sin x/x\), and the upper from \(\cos x-a\sin x\le e^{-a x}\) on \(0\le x\le\pi,\ a=A/\phi\), by differentiating \(e^{ax}(\cos x-a\sin x)\). Hence \(\Re H'=-\Re H(\Re H+A)+\Im H(\Im H+\phi)<0\) wherever \(\Re H>0\). Since \(\Re H\to+\infty\) at zero, it crosses \(\Re s_*\) precisely at 1 on this interval. At \(v\phi=\pi\) the decreasing envelope \(e^{-v\Re s_*}(1+e^{-vA})/|\xi-1|\) equals \(|f_\xi(vs_*)|\), and it dominates for every later \(v\). The case \(\phi=0\) follows directly from the same real derivative, including \(D=0\) by continuity or \(v e^{-v}\). This proves the assertion with nondegenerate maximum.

## The physical perturbation at bounded \(\xi\)

Fix \(0<a<B<\infty\) and restrict \(a\le|\xi|\le B,\ \Re\xi\ge0\). All constants in this section may depend on \(a,B\); \(\beta\) and \(\tau\) can be made absolutely small after they are fixed. Along the ray \(s=vs_*\) the real parts of \(s_*,\xi s_*\) are uniformly positive, \(\Re(\rho s_*)\ge c|\rho s_*|\), \(\Re(\gamma s_*)>0\), and \(|\gamma/\rho|\le C\tau\). They hold also in an open angular neighborhood of the ray. Rotate (1) onto this ray. Along angles between zero and \(\arg s_*\), \(\Re(\xi e^{i\theta})>0\) for the physical \(\Re\xi>0\): the integral representation of \(s_*\) places its angle between \(-\arg\xi\) and zero, with endpoints interchanged if \(\arg\xi<0\). On the connecting arcs, positive real parts of both endpoint exponents imply decay as \(|s|\to\infty\) for each fixed admissible parameter. Bounded V variation and stability suffice here.

For a point \(s\) on this ray, set \(J(s)=\int_0^s e^{-(\xi-1)l}dl,\ J_{\rm abs}=\int_0^{|s|} e^{-\Re((\xi-1)e^{i\arg s})l}dl\). The unnormalized marked single-site mass differs from \(J\) by at most \(C\tau J_{\rm abs}\). A connected activity on \(l\ge2\) prescribed labels, with no singleton normalizations, is bounded by
\[
      J_{\rm abs}^{l}(C\tau/k)^{l-1}(l-2)! .                                 \tag{2}
\]
For completeness, apply the Kruskal partition of connected graphs; stable Boltzmann factors have modulus at most one. Split each tree edge into its two directed losses, each bounded by the length of its target V coordinate. The absolute V integral with \(h_j\) incoming factors costs \(C^{h_j+1}h_j!/|\rho|^{h_j}\); the mark has bounded modulus. The product of factorials is at most \(\prod_j D_j!\), where \(D_j\) are undirected degrees. Prüfer enumeration bounds its sum over all trees by \(C^l(l-2)!\), as in the small-multiple cap proof. Multiplication by \((|\gamma|/k)^{l-1}\) proves (2).

A global bound with the oscillatory \(J\) retained is
\[
                |G(s)|\le (|J(s)|+C\sqrt{\tau}\,J_{\rm abs})^k .             \tag{3}
\]
Expand by connected components, fixing the \(p\) labels in nonsingleton components. The sum of their bounds after removal of \(J_{\rm abs}^{p}\) is at most \(b^p,\ b=C_1\sqrt\tau\). Indeed choose the component containing the first label: \(\binom{p-1}{l-1}(l-2)!k^{1-l}\le1\); induction closes since \(\sum_{l\ge2}(C\tau)^{l-1}b^{-l}\le1\) for \(C_1\) large. Sum over the \(p\) labels and absorb the singleton error. This handles every zero of \(J\) away from the saddle. Moreover \(e^{-\Re s}J_{\rm abs}\le C(1+v)e^{-cv}\) along the ray by the two positive endpoint rates.

On a fixed complex disk about \(v=1\), \(J(vs_*)\) stays separated from zero relative to \(J_{\rm abs}\), uniformly on the compact parameter set. Divide by the actual one-label masses. From (2), the sum of normalized activities containing any prescribed label with size weight \(2^l\) is \(O(\tau)\). Finite site deletion, by induction using the component containing the inserted label, gives every insertion ratio \(1+O(\tau)\). There is a holomorphic logarithm with
\[
 k^{-1}\log(e^{-ks}G(s))=\log f_\xi(s)+O(\tau).
\]
Cauchy bounds hold for its first three derivatives on a smaller disk. Thus the perturbed phase has a unique stationary point \(v_k=1+O(\tau)\) in a fixed small disk, by Rouché applied to its derivative and the nonzero second derivative at 1. The real part of its second derivative is uniformly negative on a smaller fixed disk containing \(v_k\). Translate the segment \([1-r,1+r]\) by \(v_k-1\), joining its ends inside the same disk. The side connectors have a fixed strict gap in real phase by the unperturbed quadratic drop and \(O(\tau)\) perturbation. The rest of the integration ray has a fixed strict gap by the unique global maximum and (3), taking \(\tau\) small after \(r\) is fixed. For its unbounded length use the exponential envelope following (3). Taylor expansion at \(v_k\) on the translated line now gives the nonzero Gaussian leading term with relative error \(O(k^{-1/2})\), from uniform cubic and strictly negative real quadratic bounds. This proves the first statement on \(a\beta\le|\delta|\le B\beta\) for large \(k\); take \(a\) inside the small-multiple cap to finish it.

## Increasing cutoff for the remaining closed angular sectors

Now let \(|\arg\delta|\le\pi/2-\eta,\ |\delta|/\beta\ge B\) with \(B\) sufficiently large depending on \(\eta\). Set
\[
 h=\delta-\beta,\quad z=k\beta/h,\quad \chi=\omega/h,\quad
 \alpha=\sigma/h,\quad y=hT
\]
in the physical common cutoff before (1). Up to nonzero constants the scalar is \(\int_0^\infty e^{-zy}G_-(y)\,dy\). Every U now has unnormalized density \(e^{-U}dU,\ 0\le U\le y\); V rate is \(\chi\) and pair price \(\alpha/k\). This formula continues from \(h>0\), or is obtained by rotating the physical common-cutoff ray. On a narrow sector \(|\arg y|\le c_\eta\), \(\Re(\chi e^{i\arg y})\ge c'_\eta|\chi|\), \(\Re(\alpha e^{i\arg y})>0\), and \(\Re z\ge c'_\eta|z|\). Along intervening rays from \(y\) with angle \(\arg h\) the same decay holds pointwise, since \(\omega\) stays close to real positive. In particular the exact integral can be taken along the positive real \(y\) axis.

Let \(G_\infty\) be the same partition when the U cutoff is removed. It is independent of the common ray in the narrow sector, by rotating the exponentially convergent ordered integrals. Each site may independently have its U range full, truncated \([0,y]\), or the tail from \(y\) to infinity on the shared ray. Their unmarked masses are \(1,\ 1-e^{-y},\ e^{-y}\). Their marked masses differ relatively by \(O_\eta(\tau)\): the marked corrections on the full and tail ranges are respectively \(-d/(1+\chi)\) and \(-d e^{-(1+\chi)y}/(1+\chi)\); the truncated correction is their difference, with \(|1-e^{-(1+\chi)y}|\le C\min(1,|(1+\chi)y|)\). All these measures after normalization have bounded variation, and the U absolute mass remains bounded even on a normalized tail. V moments still provide \(C_\eta^{h_j+1}h_j!/|\chi|^{h_j}\). The tree and site deletion estimates (2) consequently give normalized insertion ratios \(1+O_\eta(\tau)\) for *every* combination of the three site laws. In particular \(G_\infty\ne0\).

Replace the full U laws by truncated laws consecutively. With other sites held fixed, the partition with the tail at the current site divided by that with the full site equals the ratio of the one-body masses times the ratio of the two normalized insertions; the common deleted partition cancels. This gives \(e^{-y}(1+O_\eta(\tau))\) uniformly and with its actual complex phase. Thus
\[
 G_-(y)/G_\infty=\prod_{i=1}^k[1-e^{-y}(1+O_\eta(\tau))].
\]
On the real ray its modulus is at most \(\exp[-(1-C_\eta\tau)k e^{-y}]\). At \(Y=\Re y\) large in the sector it has a holomorphic logarithm
\[
        G_-(y)/G_\infty=\exp[-k e^{-y}D(y)],\quad
        D(y)=1+O_\eta(\tau+e^{-Y}).
\]
Cauchy on sector disks gives \(D^{(j)}=O_{\eta,j}(Y^{-j})\) through order three in a smaller sector.

Here \(L=\log(k/|z|)\) is arbitrarily large by the choice of \(B\), and \(|z|\ge(1-\beta)/(2|\delta|)\) since \(n-k\ge1\). Decrease the fixed cap to make \(|z|\) arbitrarily large as well. The phase \(\Phi=zy+k e^{-y}D(y)\) has saddle \(y_*=L-i\arg z+\log[D(y_*)-D'(y_*)]\), uniquely in a small disk at \(L-i\arg z\) by contraction. Use the horizontal ray through \(y_*\) from \(\Re y=L/2\) onward, joined vertically to the initial real segment. On that segment and connector the damping is at least \(c_\eta k e^{-L/2}\), using the real bound first, then \(|\Im y_*|\le\pi/2-\eta/2\) and \(D\) close to one. This dominates \(|z|(L+C)\), the size of the absolute saddle phase. On the horizontal ray the phase difference divided by \(z\) is
\[
 x+\{e^{-x}D(y_*+x)-D(y_*)\}/[D(y_*)-D'(y_*)],\qquad x\in\mathbb R.
\]
For \(|x|\le1\) its real phase difference is \(\ge c_\eta |z|x^2\), by Taylor with integral remainder and \(\Phi''(y_*+x)=ke^{-y_*-x}(D-2D'+D'')=z e^{-x}(1+o_\eta(1))\). Here errors can be arbitrarily small by increasing \(B\) and reducing \(\tau\). For \(x\le-1\) on this ray compare to \(z(e^{-x}-1+x)\), with an error at most \(o_\eta(1)|z|(e^{-x}+1)\); likewise for \(x\ge1\), where the error is \(o_\eta(1)|z|\). This proves strict Gaussian localization and integrable exponential tails. The connecting arc at infinity vanishes by \(\Re z>0\). The cubic derivative bound and the nonzero complex Gaussian give relative error \(O_\eta(|z|^{-1/2})\). Hence the scalar cannot vanish. The bounded ratio result supplies the rest of the cone. Finally, enlarge the long-side constants for finitely many small ranks using the known quadratic sufficient threshold.
