# A uniform linear sufficient dimension for the full matching disk

There is an absolute constant \(C<\infty\) such that the literal exponential minimum matching-cost transform has no zero on \(|u|<1,\ u=kz/(mn)\), for all integers \(m\ge n\ge k\ge2\) with \(m\ge Ck\). Dimensions may be transposed. The constant here is existential. Boards with both side ratios between one and this threshold remain outside the general full-disk conclusion.

It suffices to treat small positive shorter-side surplus \(\beta=1-k/n\), small \(\tau=k/m\) and a fixed neighborhood of \(\delta=1-u=0\). For \(\beta\) bounded below use [the nonsaturated linear theorem](UNIFORM_NONSATURATED_LINEAR_DISK.md). At \(\beta=0\) use [the saturated half-plane theorem](saturated-polymers.md), which applies already at \(m\ge18k\). For small \(\beta>0\) the off-cap finite-row estimate needs \(m\ge Ck/|\delta|\) (see [the logarithmic dimension proof](TANGENTIAL_LOGARITHMIC_FULL_DISK.md)). Bounded \(|\delta|/\beta\) and every fixed closed nontangential sector are covered by [the closing-surplus saddle](CLOSING_SURPLUS_SADDLE.md). We remove the condition \(|\delta|\log(|\delta|/\beta)\le a\) from the remaining tangential saddle.

## Geometry and the conditional minimum law

Use the exact positive-pair integral (2)–(3) of [the logarithmic dimension proof](TANGENTIAL_LOGARITHMIC_FULL_DISK.md). Write
\[
 b=|\delta|,\quad h=\delta-\beta,\quad r=u+h=1-\beta,\quad
 \sigma=\tau r,\quad p=\tau\beta+\sigma/k,\quad
 z=k\beta/h,\quad L=\log(|h|/\beta),\quad \theta=\arg h .
\]
Here \(b\) is small, \(L\) can be taken arbitrarily large, and after conjugation \(|\theta-\pi/2|\le1/20,\ \Im h\asymp b,\ |h|\asymp b\). In particular \(1/k\le\beta/(1-\beta)\), \(p\le C\tau\beta\) and \((kb)^{-1}\le C e^{-L}\).

As before \(y=hT=Y+iI,\ T=P+iQ\). Choose \(p_0=1/5\). For large \(Y\), work in the region
\[
 I\ge p_0/3+c_1(Y-L)_+,\qquad I\le 1.15Y,                                \tag{1}
\]
where \(c_1>0\) is a small absolute constant, e.g. \(1/10\). The saddle contours of the preceding proof lie strictly inside except that the initial, bounded-\(Y\) part is treated separately below. The region is invariant under increasing \(y\) along \(1+i\). It has room for fixed-radius Cauchy disks near the saddle and along its two rays at large \(Y\), after shrinking to the actual contours. Then \(Q<-P/\sqrt3\) since \(\arg y\le\arctan(1.15)<\theta-\pi/6\); \(P>0\) follows also from the next estimate. Use the physical path at angle \(-\pi/6\) to \(T_0=P-iP/\sqrt3\), then vertically downward to \(T\). Let \(\ell(t)\) be distance along this path. The coordinate \(\Re t\) is nondecreasing, and \(\Re(ht)\) increases with slope at least \(c b\) per unit length.

The physical circle implies \(2\Re\delta>|\delta|^2\), and hence
\[
 2r\Re h-|h|^2=2\Re\delta-|\delta|^2-2\beta+\beta^2\ge-2\beta,\qquad
 2rP-Y\ge \frac{2r\,\Im h\, I-2\beta Y}{|h|^2}\ge c I/b .               \tag{2}
\]
Indeed \(Y\le L+C I\) here and \(\beta/|h|=e^{-L}\). Also \(\ell(T)\le C(Y+I)/b\le C P/b\) by (2). The following bounds will absorb small endpoint fields, including on the outgoing infinite rays:
\[
 (\beta+1/k)P\le C e^{-L}(Y+I)
                  \le C e^{-L}(L+C I),\qquad rP\ge Y/2+cI/b.              \tag{3}
\]
Constants below are absolute. The estimates are uniform as \(b\downarrow0\).

The U laws in \(G(y)\) are now *all truncated* at \(T\). Integrate each independent V against its first meeting with its U, and keep \(M=\min(U,V)\). On the ordered path, the site's unnormalized law is the sum of the following two measures, with \(0\le M\le T\):
\[
 \begin{array}{ll}
 U=M:                  & h e^{-rM}dM,\\
 M\le U\le T:           & u e^{-rM}dM\, h e^{-h(U-M)}dU .
 \end{array}                                                               \tag{4}
\]
Here the first term has already integrated the full V tail. The identity is first an ordered exponential integral and then continues along the common bent path. Its total mass is \(1-e^{-y}\), by direct integration or independence in the original law. Divide by this quantity to obtain the normalized bare site law. It stays separated from zero at large \(Y\).

The real decay rate \(r\) in (4) is essential. On the first path piece M has exponential decay in \(\ell(M)\). On the vertical part its density is bounded by \(C e^{-rP}\,|dM|\) after the U-residual integral, which has mass \(O(1)\) and mean additional length \(O(1/b)\). This also holds if the residual integrand is multiplied by \(e^{C\tau\Re(U-M)/k}\), since \(C\tau/k<cb/2\) after fixed choices. Although the vertical part can be long, (2)–(3) show that each fixed power of \(\ell(T)\), multiplied by \(e^{-cP+c_2/b}\), is bounded uniformly for small fixed \(c_2>0\). In particular the ordinary U and M absolute length means are \(O(1/b)\) and \(O(1)\), respectively.

## Pointwise root control without a full \(\tau P\) loss

The physical gas with any subset of the \(k\) sites has single-site exponent \(pM\), and distinct-pair exponents
\[
 B_{ij}=\sigma[\min(M_i,U_j)+\min(M_j,U_i)]/k .
\]
We also allow uniform one-body fields
\[
    \frac{\sigma}{k}\{s_1 M+s_2\min(t,U)\},\qquad 0\le s_1,s_2\le1,       \tag{5}
\]
at any fixed path point \(0\le t\le T\). Their presence does not change the constants below. Divide by marked one-site masses; relative to the bare normalized sites they are \(1+O(\tau)\). Indeed \(|e^w-1|\le |w|e^{\max(0,\Re w)}\), and the absolute moments of \(M,U\) just described remain bounded by \(C,C/b\) with \(e^{2\tau\Re M+C\tau\Re U/k}\) inserted. For this, use the residual integral in (4) first and absorb \(e^{C\tau\Re M}\) in its first-piece exponential decay or its vertical \(e^{-rP}\).

For ordinary connected activities, Kruskal's tree partition estimates the product of all positive real exponential costs by \(\prod_j e^{\sigma\Re M_j}\), since the path has nondecreasing real coordinate. The remaining tree edges have kernels bounded by
\[
 \frac{C\tau}{k}\{\min(\ell(M_i),\ell(U_j))+
                             \min(\ell(M_j),\ell(U_i))\}.
\]
Exactly as in the logarithmic dimension proof, attach unordered child subtrees with
\[
             A(M)=C_1\tau [1+\min(\ell(M),1/b)] .
\]
With the extra factor \(e^{A(M)}\), all needed ordinary dominating measures still have bounded mass, M length mean \(C\), and U length mean \(C/b\). On the first piece absorb \(C_1\tau\ell(M)\) in exponential decay; on the second absorb \(C_1\tau/b\) in (2), together with the previously noted polynomial lengths. Choose \(C_1\) sufficiently large, then \(\tau\) sufficiently small, so these moment constants can be bounded before \(C_1\) is chosen. The integral of the edge against a child measure with \(e^{A}\), summed over at most \(k\) child labels and multiplied by the fixed size weight, is at most \(A(M_{\rm parent})\). The exponential series for unordered children bounds the sum of nonempty forests at a prescribed root spin by \(e^{A(M)}-1\). Its root integral is \(O(\tau)\), using \(e^A-1\le A e^A\) and the uniform M first moment. Consequently finite site deletion gives \(1+O(\tau)\) normalized insertion ratios, uniformly for all subsets and fields (5). Bare unnormalized individual insertions are thus \((1-e^{-y})(1+O(\tau))\).

For the *pointwise* complex marginal of a particular root \(j\), the same proof permits a sharper stability accounting. In each root-containing connected graph, charge all positive exponential factors from pairs between the root and any other vertex \(i\) to \(i\), by
\[
       \Re B_{ij}\le(\sigma/k)(\Re U_i+\Re M_i).
\]
All other pairs are charged as before. Thus only neighbors' ordinary dominating measures acquire \(e^{\sigma(\Re U_i+\Re M_i)/k}\), already allowed by the residual bound. No \(e^{\sigma\Re M_j}\) is needed at the root. Expand the fixed-spin insertion by its root-connected component and divide by the common deleted partition. The ratios of the complements cost at most the previous exponential size weight. The resulting pointwise bound is \(C e^{A(M_j)}\); the denominator for the full, integrated insertion is separated from zero. Hence the absolute root marginal for the system with (5) is bounded by
\[
 C e^{A(M)} e^{(p+\sigma/k)\Re M+(\sigma/k)\Re\min(t,U)}
       \,|d\mu(U,M)|,                                                       \tag{6}
\]
where \(|d\mu|\) means the sum of the absolute values in (4) divided by \(|1-e^{-y}|\). In particular its M and U means are bounded by \(C,C/b\). The absence of a full \(\tau\Re M\) term in (6) will be used when M and the inserted root are simultaneously late.

## Endpoint insertion and the second late lifetime

Let \(Z_0\) denote the partition of \(k-1\) ordinary truncated sites with their original interactions and single-site normalization, before dividing their bare masses out. Write \(Z_{\rm pt}\) for the same integral after inserting the \(k\)th U deterministically at \(T\), integrating its V with its own unit-mass law. The full cutoff derivative, including the original \(h e^{-hU}\) in physical time, is exactly
\[
              G'(y)=k e^{-y} Z_{\rm pt},\qquad
              G(y)/Z_0=(1-e^{-y})(1+O(\tau)).                              \tag{7}
\]
For the first identity differentiate the ordered cube integral at its endpoint, or differentiate the underlying real expression and continue. Equality at V coincidences does not affect the integral. The second assertion is the ordinary insertion estimate.

With \(U_{\rm root}=T\), every incoming \(\min(M_j,U_{\rm root})\) equals \(M_j\). Let \(W(t)\) be the ratio to \(Z_0\) after adding the field \((\sigma/k)[M_j+\min(t,U_j)]\) to every remaining site, and \({\mathbb P}_t\) its normalized complex law. At \(t=0\) it has only the extra M field. Integration of the root V by parts gives the exact identity
\[
 \frac{Z_{\rm pt}}{Z_0}
 = W(0)+\int_0^T e^{-(u-p)t}\,W(t)
       \left[p+\frac{\sigma}{k}\sum_{j=1}^{k-1}{\mathbb P}_t(U_j>t)\right]dt.       \tag{8}
\]
Indeed for fixed other spins the root reward at \(\min(V,T)=t\) is \(\exp[p t+(\sigma/k)\sum_j\min(t,U_j)]\), times the incoming field. Its derivative along the ordered contour supplies precisely the bracket before averaging; the exponential V survival is \(e^{-ut}\). For the size of the field change interpolate its real coefficient from zero to one. Its log derivative is bounded by \((\sigma/k)\sum_j {\mathbb E}_{\rm abs}[\ell(M_j)+\min(\ell(t),\ell(U_j))]\); (6) applies all along that interpolation. Thus
\[
 W(0)=1+O(\tau),\qquad |W(t)|\le\exp[C\tau(1+\min(\ell(t),1/b))].          \tag{9}
\]
On the initial straight piece \(\Re(ut)\ge c\ell(t)\), and \(|{\mathbb P}_t(U_j>t)|\le C\) by the marginal mass bound. Its contribution to (8) is \(O(\tau)\).

For \(t\) on the vertical piece write \(H=\Re(ht)\), increasing to \(Y\), with \(|dt|\le C\,dH/b\). Bound the right side of (6) on the event \(U>t\). Its one-body fields have modulus cost at most \(e^{C\tau(\beta+1/k)P}\). If \(M\) is on the first piece, only the second row of (4) can give \(U>t\), and its residual integral from \(t\) onward costs \(C e^{-H+\Re(hM)}\). The first-piece integral of \(e^{A(M)+\Re(hM)-r\Re M}\) is bounded. For late M, use \(e^{A(M)}\le C e^{C\tau/b}\), \(e^{-r\Re M}=e^{-rP}\). When \(M\le t\) the residual costs \(C e^{-H+\Re(hM)}\), whose integral over preceding *vertical* M is \(O(1/b)\). For \(M>t\), the remaining interval has length at most \(C(Y-H)/b\), and the residual costs \(O(1)\); the \(U=M\) row is included here. This gives
\[
 |{\mathbb P}_t(U_j>t)|
 \le C e^{C\tau(\beta+1/k)P}
 \left[e^{-H}+\frac{1+Y-H}{b} e^{-rP+C\tau/b}\right].                    \tag{10}
\]
No factor \(Y\) multiplies the second term at its upper endpoint.

Since \(\Re(ut)=rP-H\), equations (8)–(10) bound the vertical contribution by \(O(\tau)\). Explicitly the isolated \(p\) term is bounded by
\[
   C(p/b)e^{-rP+Y+C\tau/b+pP}.
\]
Use \(p/b\le C\tau e^{-L}\). If \(Y\le L\) the remaining exponent is absorbed by \(rP\ge cI/b\); if \(Y>L\) then \(Y-L\le C I\), absorbed by the same margin. Equation (3) controls \(pP\). The first term of (10) contributes at most
\(C\tau\ell(T)e^{-rP+C\tau/b+C\tau(\beta+1/k)P}\), again \(O(\tau)\) by (2)–(3). The second contributes at most
\[
 C\tau b^{-2}\exp[-2rP+Y+C\tau/b+C\tau(\beta+1/k)P],
\]
because \(\int^{Y}e^H(1+Y-H)dH\le2e^Y\). Apply the *two-lifetime* physical margin \(2rP-Y\ge c I/b\) in (2), with \(I\ge p_0/3\), reducing \(\tau\) after the constants are fixed. This absorbs both the exponential correction and \(b^{-2}\). All three conclusions hold throughout (1), including the infinite outgoing tails. Thus (8) gives \(Z_{\rm pt}/Z_0=1+O(\tau)\).

## Recover the common-cutoff saddle

From (7) we have the uniform holomorphic logarithmic derivative
\[
        \frac{G'(y)}{G(y)}
             =\frac{k e^{-y}}{1-e^{-y}}(1+O(\tau)).                        \tag{11}
\]
Integrate from \(y\) to infinity in direction \(1+i\). It remains in (1); the integral of the absolute error is bounded by \(C k\tau e^{-Y}\). At infinity \(G\) tends to the untruncated \(G_\infty\) on that good ray, since the corresponding physical angle tends to \(\pi/4-\theta\) and the U and V rates both decay strictly there. One may use straight rays in a small neighborhood of this direction and dominated convergence on ordered integrals: for fixed parameters and rank both rates have uniform positive real decay, and (3) of the preceding manuscript is bounded by \(e^{2\tau\sum\Re V_i}\). The untruncated integral is ray independent in the intervening sector to \(-\pi/6\) and is nonzero by the straight-ray ordinary site expansion. Thus
\[
    G(y)/G_\infty=\exp[-k e^{-y}D(y)],\qquad D(y)=1+O(\tau+e^{-Y}).         \tag{12}
\]
The actual branch is fixed by integration to infinity; the leading term follows from \(k\log(1-e^{-y})\). The integration of holomorphic (11) locally uniformly defines a holomorphic exponent. Fixed-radius Cauchy disks give the needed three derivative bounds \(O(\tau+e^{-Y})\) on the large-\(Y\) paths. On the initial ray and the early horizontal part of bounded \(Y\), the original full/tail insertion bound of the logarithmic proof still applies verbatim: on the bent portion at \(I=p_0\), \(P\ge c/b\ge4Y+c_0/b\) for any fixed bounded \(Y\) after reducing the cap. Small \(Y\) on the straight good ray was unrestricted there.

All ingredients of the two-ray saddle proof in TANGENTIAL_LOGARITHMIC_FULL_DISK.md now hold without \(bL\le a\). Namely the saddle is \(L+i\theta+O(\tau+e^{-L})\); the incoming horizontal part has height \(p_0\) then tilts by \(-1-i\tan(\theta/2)\) in its reverse orientation; the outgoing direction is \(1+i\tan(\theta/2)\). These lie in (1) with slack at large \(Y\), and (12) supplies exactly the same normalized phase, derivative bounds and early suppression. Its nonzero local Gaussian has relative error \(O(|z|^{-1/2})\); \(|z|\ge(1-\beta)/(2b)\). The same infinite-ray deformation in physical time applies, independently of \(L\), since \(\Re(\delta e^{i\varphi})\) stays positive between the physical and outgoing angles. Taking \(b\) sufficiently small completes the cap. The reductions in the first paragraph then give the full disk with an absolute linear sufficient dimension at every rank, increasing the constant for bounded small ranks by the quadratic theorem if needed.
