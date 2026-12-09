# Linear long dimension in the simultaneous small-surplus, near-first-pole regime

Put \(\Lambda=\log(2k)\), \(u=kz/(mn)\), \(\beta=(n-k)/n\). There are absolute constants such that, for \(m\ge n\ge k\), the literal matching transform is nonzero if
\[
       m\ge Ck,\qquad |u|<1,\qquad
               \max(\beta,|1-u|)\le \Lambda^{-4}.                            \tag{1}
\]
Consequently \(m\ge Ck\Lambda^4\) suffices for the *entire* disk at \(\beta\le\Lambda^{-4}\), by the away-from-pole finite-log bound. For \(\beta>\Lambda^{-4}\), the surplus-sensitive Gaussian proof gives the full disk when \(m\ge C k\Lambda[(k/\beta)^{1/4}+\beta^{-1}]\). Jointly these bounds in particular suffice uniformly at \(m\ge C k^{5/4}\Lambda^2\) after enlarging \(C\) for small ranks. We use only the natural finite queue rows and labelled-set deletion of the preceding manuscripts.

## A smooth approximate logarithm near the pole

Use the notation \(L,X,Y,P,g,G,A,\gamma,\eta\) of [the stage proof](STAGE_APPROXIMATION_FULL_DISK.md), and the logarithmic-stage relative norms of [the logarithmic-stage proof](LOG_STAGE_FULL_DISK.md). We can suppose \(k\) sufficiently large and \(\theta=k/m\le1/30\); bounded ranks are covered by increasing \(C\) and using the known quadratic theorem. Put
\[
 b=n-k,\qquad Q=\Lambda^2,\quad D=\lceil d_0\Lambda\rceil,\quad
 N=\lceil n_0\Lambda\rceil,\quad J=\lceil (b+D)Q\rceil .
\]
The absolute constants \(d_0,n_0\) will be chosen large, in that order. For every fixed such choice, \(j\ge J\gg b+D\) and \(2J+1<k/2\) for large \(k\). On the complex \(1/8\)-neighborhood of \([\log J,\log k]\) in \(\zeta=\log z\), one has \(|g/z|+d|G_d/z|\le C/Q\) for \(d\le D\) because \(b/|z|+|1-(n/k)u|\le C/Q\). Reserve \(N+5\) strips of width \(w_d=C_0/J+C_1/(dQ)\) per degree. Their total is \(O(ND/J+N\log(2D)/Q)=o(1)\). Choose the absolute \(C_0,C_1\) as in [the degree-window proof](DEGREE_WINDOWS_FULL_DISK.md), so the unit backward stage shift stays within one strip and \(-G_d\Delta\) has relative-norm cost at most \(1/4\) per application. In particular a fixed \(1/16\)-neighborhood is retained.

Define \(\widetilde L=\sum_{d\le D}\widetilde L_d t^d\) exactly as there by the \(N\)-term Neumann sum for each \(B_d\). The three bounds
\[
  \|\Delta\widetilde L_d\|,\quad \|\widetilde Y_d\|,\quad
                  d\|\widetilde L_d/z\|\ \le C^d
\]
hold on the retained domain by the same degree-one leading term and scalar majorant. Here \(Y=-D_t L_{\rm old}/z\), \(D_t=t\partial_t\). Define the polynomial \(X^\circ=\gamma D_t\widetilde L-m\eta t\), \(E=\exp(-\Delta\widetilde L)\), and \(S=E(1+\widetilde Y)-(1+X^\circ)\). At \(d\le D\) the derivation of the regular difference equation gives
\[
 S_d=-\frac d g\big((1+G_d\Delta)\widetilde L_d-\widetilde B_d\big).
\]
This identity extends across zeros of \(g\): the exact residual is up to sign \((G_d\Delta)^N\widetilde B_d\), and \(dG_d/g=1-d/z\). Cancel its outer \(G_d\) *before* estimating. The remaining difference costs \(C(1+w_d^{-1})\) on the relative norm; its input has norm at most \(4^{1-N}C^d\). Thus \(|S_d|\le C^d\,k^2\,4^{-N}\), on a fixed retained neighborhood. This also proves that \(X^\circ_d=(E(1+\widetilde Y)-1)_d-S_d\) has analytic removable singularities at those zeros and is bounded by \(C'^d\) after increasing \(n_0\). At \(d>D\), \(X^\circ_d=0\), and \(|(E(1+\widetilde Y))_d|\le C'^d\) at every degree by the same geometric coefficient bounds. All constants in these base geometric bounds can be chosen independent of \(d_0,n_0\); only the lower bound on \(k\) depends on them. Consequently on a sufficiently small absolute mark disk the scalar mismatch \(S\) is \(O(k^{-10})\), by taking \(d_0,n_0\) large. The same holds in the absolute coefficient-sum norm on a slightly smaller fixed disk.

## Straighten the stiff derivative

Let \(\Phi_j=\sum_{d=0}^j m^d q_{j,d} t^d/d!\) be the physical row and write \(R_j=\Phi_j \exp(-\widetilde L_j)\). Define a mark coordinate and its local inverse by
\[
          \xi_j(t)=t\exp\left(\sum_{d=1}^D X^\circ_{j,d}t^d/d\right),
                 \qquad t=\tau_j(\xi).
\]
For all stages in the retained neighborhood these are uniformly analytic on small absolute disks about zero and inverse there. For example the exponent is \(O(t)\), its derivative is bounded, and solving \(t=\xi e^{-\sum X_d^\circ t^d/d}\) is a contraction on \(|t|\le2|\xi|\) for small \(\xi\). These estimates and all coefficient-sum bounds below apply on a fixed disk after shrinking its radius by an absolute factor. The identity \(D_t=(1+X^\circ)D_\xi\) holds on composed functions. Write \(\widehat R_j=R_j\circ\tau_j\), \(h_j=\xi_{j-1}\circ\tau_j\), and \(\rho_j=(S/(1+X^\circ))\circ\tau_j\). The literal physical differential row gives through degree \(j\)
\[
 (1+\gamma_j D_\xi)\widehat R_j
   =(1+\rho_j)(\widehat R_{j-1}\circ h_j)
      -\frac{E\circ\tau_j}{j}\,D_\xi(\widehat R_{j-1}\circ h_j).              \tag{2}
\]
Indeed the physical row is \((1+\gamma D_t-m\eta t)\Phi_j=(1-D_t/j)\Phi_{j-1}\) through degree \(j\); division by \(\exp\widetilde L_j(1+X^\circ)\) gives (2). The hypothetical coefficient of \(\widehat R_{j-1}\) at degree \(j\) enters with its multiplier \(1-j/j=0\). Thus this is an exact linear operator from coefficients through \(j-1\) to coefficients through \(j\).

For adjacent integer stages \(j>J\), Cauchy's estimate on the fixed remaining \(\zeta\)-neighborhood gives \(|\Delta X^\circ_{j,d}|\le C^d/j\). Consequently \(h_j(\xi)/\xi-1=O(\xi/j)\): the ratio is the exponential of the difference of the two coordinate exponents, evaluated at \(\tau_j\). Its derivative (and its coefficient sum after shrinking the disk) has the same analytic bound in the sense below. Also \(E\circ\tau_j-1=O(\xi)\), \(\|\rho_j\|_r\le Ck^{-10}\), \(\rho_j(0)=0\), where \(\|f\|_r=\sum |f_d|r^d\), and \(r>0\) is sufficiently small and absolute. All necessary shrinking of disks can be taken before choosing \(d_0,n_0\).

For a single input monomial \(\xi^\ell\), \(1\le\ell\le j-1\), divide its output norm by \(r^\ell\). The diagonal coefficient has modulus \(|A_{j,\ell}|\). The total off-diagonal contribution is at most \(C r\ell/j+Ck^{-10}\). Here are details. Put \(h_j=\xi(1+a)\); by Cauchy on a disk larger by a fixed factor, \(\|a\|_r+\|D_\xi a\|_r\le Cr/j\). Thus \(\|(1+a)^\ell-1\|_r\le Cr\ell/j\), and \(\|D_\xi h_j^\ell\|_r/r^\ell\le C\ell\). In the main \((1-D_\xi/j)h_j^\ell\) term drop degrees beyond \(j\); the factor \(|1-d/j|\le1\) at every retained degree. The remaining derivative error has norm at most \(\|E\circ\tau_j-1\|_r C\ell/j\). The residual term costs \(Ck^{-10}\). Dividing each coefficient by \(1+d\gamma_j\) multiplies its modulus by at most three, except that on the diagonal one keeps the exact \(A_{j,\ell}=(1-\ell/j)/(1+\ell\gamma_j)\). The operator maps each input degree only to that degree and higher. In particular with \(|A_{j,\ell}|\le1-c\ell/j\) and a small enough absolute \(r\), the entire operator on positive degrees has norm at most \(1+Ck^{-10}\) at all stages. The constant input one maps to one plus a positive-degree source of norm \(O(k^{-10})\).

## Forget the incoming row and recover the physical endpoint

For \(J<j\le2J\), we have \(J|1-u|\le C(b+1)\), since \(D=O(\Lambda)\). For all degrees \(1\le\ell<j\), the stage multiplier satisfies the stronger damping
\[
                 |A_{j,\ell}|\le 1-c\min(\ell/(b+1),1).                       \tag{3}
\]
For \(\ell\le j/2\), its \(G=p+t(1-u)\) has \(p\ge c b/\ell\), \(|G|\le C(b+1)/\ell\), using \(J\gg b,\ j<k/2\); hence \(1-|A|\ge c(1+2\Re G)/|1+G|^2\ge c'\min(\ell/(b+1),1)\). For \(\ell>j/2\), the general bound \(1-c\ell/j\) suffices. The \(Cr\ell/j\) chart loss above is absorbed here as well since \(j>b+1\). On the subspace of modes at least \(\ell\), which (2) preserves, the product of the \(J\) operators across this window therefore has norm at most
\[
                  C\exp[-cJ\min(\ell/(b+1),1)] .                              \tag{4}
\]

At row \(J\), the physical stationary moment translation of [the quadratic proof](uniform-quadratic-rectangles.md) gives \(|m^d q_{J,d}|\le(CJ)^d\). For clarity restrict its translation proof to stages \(s\le J\). Its center \(p_s=(b+s)/(m(n/k)u-b-s)\) has supremum \(C(b+J)/m\) there and total variation \(CJ/m\), since \(|u|\ge1/2,\ m\ge30k\); its bound \(B_J+\max|p_s|\) is thus \(CJ/m\) because \(J\ge b\). Consequently \(\|\Phi_J\|_t\le \exp(CJt)\) for positive radii \(t\). Since \(\|\widetilde L_J\|_t\le CJ t\) and \(\|\tau_J\|_r\le Cr\), the incoming \(\|\widehat R_J\|_r\le e^{CrJ}\). At mark radius \(1/(CJ)\) the same norm is bounded, so each individual coefficient has modulus at most \((CJ)^d\) after increasing the constant.

Decompose the incoming nonconstant row into its individual monomials through degree \(J\), and propagate each separately by (2). Those with \(\ell\le b+1\) have total outgoing norm at most \(\sum_{\ell\ge1}(CJ)^\ell e^{-cJ\ell/(b+1)}=o(1)\), by (4) and \(J/(b+1)\ge Q=\Lambda^2\). For larger \(\ell\), (4) times the entire incoming norm gives \(Ce^{-cJ+CrJ}=o(1)\) on making \(r\) smaller once more. The later product has norm at most \((1+Ck^{-10})^k\). All the positive-degree sources from the constant term together cost \(O(k^{-9})\), using the same general norm bound. Thus the sum of absolute coefficients through degree \(k\) of \(\widehat R_k-1\) at radius \(r\) is \(o(1)\). Truncated logarithms in this finite series algebra are now well-defined and have bounded norm. Returning to \(t\) on a smaller fixed disk (where the coefficient norm of \(\xi_k(t)\) is at most \(r\)) yields
\[
                      d|L_{k,d}|\le k C_{12}^d \qquad(1\le d\le k).
\]
Indeed \(L_k=\widetilde L_k+\log\widehat R_k(\xi_k(t))\) through the required degree and \(d|\widetilde L_{k,d}|\le k C^d\). The physical labelled-set deletion criterion proves (1) at \(m\ge C k\). The stated full-disk consequences follow by the two parameter splits in the first paragraph. The argument does not establish unrestricted zero-freeness in the remaining dimension ranges.
