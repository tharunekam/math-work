# A uniform seven-fifths threshold up to an arbitrarily small power

For every \(\varepsilon>0\) there is \(C_\varepsilon<\infty\) such that the physical matching transform is zero-free on its entire conjectured disk whenever
\[
             m\ge n\ge k\ge2,\qquad m\ge C_\varepsilon k^{7/5+\varepsilon}.   \tag{1}
\]
There is also a stronger threshold \(C_\varepsilon k^{11/8+\varepsilon}\) when the shorter-side surplus fraction satisfies \((n-k)/n\le k^{-1/4}\). The roles of the two sides may be transposed.

The [common-window proof](COMMON_WINDOW_FULL_DISK.md) used a fixed-width complex neighborhood of a segment of stage indices. Passing to the logarithm of the stage index gives each part of the segment a complex neighborhood proportional to its own stage. We can choose the beginning of that segment as a function of the physical surplus and obtain the following lemma.

**Lemma.** Fix \(0<p<1/4\) and \(q>p\), and set \(\alpha=(1-p)/2\). If \(\beta=(n-k)/n\le k^{-q}\), then \(m\ge C_{p,q}k^{1+\alpha}\log(2k)\) suffices for the full disk.

Throughout its proof the constants may depend on \(p,q\). Use the finite log hierarchy, scalar function \(P\), multipliers \(g,G,A\) and exact equation \((1+G\Delta)L_d=B_d\) of [the stage proof](STAGE_APPROXIMATION_FULL_DISK.md). The physical bounds, comparison and terminal partition argument are the ones in that proof and the common-window proof. Write \(b=n-k\), \(\Lambda=\log(2k)\). We may assume \(k\) sufficiently large, \(\theta=k/m\le1/30\), and \(|1-u|\le k^{-\alpha}\), since the complement is handled by \(j|\gamma_j|\le C/|1-u|\) and \(d S_{j,d}/j\le9\).

Choose \(\nu>0\) so small that
\[
       p+4\nu<\min(q,\alpha),\qquad
       2\alpha>3p+8\nu,\qquad 2p+4\nu<1.                                    \tag{2}
\]
This is possible since \(p<1/4\). Take
\[
 D=\lfloor k^p\rfloor,\qquad N=\lfloor k^{p+\nu}\rfloor,\qquad
 J=\left\lceil (b+1)k^{p+4\nu}+k^{2p+4\nu}\right\rceil.                     \tag{3}
\]
With \(b\le2k^{1-q}\) for large \(k\), we have \(2J+2<k\), \(J\gg b+D\). We record two useful bounds
\[
             k^{p+4\nu}\le J/(b+1)\le C k^{2p+4\nu}.                        \tag{4}
\]

## Holomorphic functions of the logarithmic stage

Use a fixed complex \(1/8\)-neighborhood of the real interval \([\log J,\log k]\) in the variable \(\zeta\), writing \(z=e^\zeta\). Thus \(|z|\asymp e^{\Re\zeta}\), \(\Re z\ge c|z|\), \(cJ\le|z|\le2k\), and \(|1-z/m|\ge1/2\). The unit backward step in \(z\) is
\[
      \Xi(\zeta)=\zeta+\log(1-e^{-\zeta}),\qquad
             |\Xi(\zeta)-\zeta|\le C/|z|.
\]
Here the analytic branch of \(\log(1-h)\) near \(h=0\) applies uniformly. For \(v=(n/k)u\), the formula \(g(z)=z[b+(1-v)z]/[(z+b)(1-z/m)]\) and (2)--(4) show that
\[
  \left|g(z)/z\right|+d\left|G(z,d)/z\right|\le C k^{-p-4\nu}.
\]
Indeed \(|1-v|\le |1-u|+b/k\) since \(|u|\le1\), while \(b/|z|\le Ck^{-p-4\nu}\), \(b/k\le 2k^{-q}\), and \(D/J=o(1)\).

When handling degree \(d\le D\), reserve \(N+5\) successive strips of width
\[
              w_d=C_0/J + k^{-p-3\nu}/d,
\]
using a sufficiently large absolute \(C_0\). Their total over all degrees is \(O(ND/J + N k^{-p-3\nu}\log(2D))=o(1)\). Hence a fixed \(1/16\)-neighborhood of the entire logarithmic interval remains after the construction. For any holomorphic stage function \(f(z)\), use the relative norm \(\|f/z\|\), taking the supremum on the relevant \(\zeta\)-domain. Cauchy's estimate on one smaller strip gives
\[
        \|\Delta f\|_{\rm smaller}\le C(1+w_d^{-1})\|f/z\|_{\rm larger}.
\]
To verify it, write \(f(z)=z\,h(\zeta)\), so \(\Delta f=z[h(\zeta)-h(\Xi)]+h(\Xi)\); apply the derivative estimate to \(h\) on the straight segment to \(\Xi\), which stays inside the larger strip with clearance \(w_d/2\). Therefore the operator \(-G(\cdot,d)\Delta\) on these relative norms costs at most
\[
      C k^{-p-4\nu}(1+w_d^{-1})/d \le k^{-\nu/2}                            \tag{5}
\]
per application, for large enough \(k\). The old-stage shift used in \(Y=-D_t L(z-1)/z\) costs just one strip, since \((z-1)/z\) is bounded.

Construct the smooth coefficients \(\widetilde L_d=\sum_{i=0}^{N-1}(-G\Delta)^i\widetilde B_d\) in order \(d\le D\), with \(\widetilde B_d\) computed from the lower degrees of \(\widetilde P\). The domain allocation per degree is unchanged from the preceding proofs. At degree one, the leading \(\widetilde B_1=z/(1-z/m)\) has \(\|\widetilde B_1/z\|+\|\Delta\widetilde B_1\|=O(1)\). The rest of this sum has relative norm \(O(k^{-p-4\nu})\) because its first term has that bound and the other applications contract. One further Cauchy estimate, together with \(w_1^{-1}\le k^{p+3\nu}\), gives \(\|\Delta\widetilde L_1\|+\|\widetilde Y_1\|+\|\widetilde L_1/z\|=O(1)\).

For \(d\ge2\), \(\|\widetilde L_d/z\|\le (Ck^{-p-4\nu}/d)\|\widetilde P_d\|\). Consequently each of \(\|\Delta\widetilde L_d\|,\|\widetilde Y_d\|,d\|\widetilde L_d/z\|\) is at most \(C'\|\widetilde P_d\|\), using (5). The same scalar majorant for the nonlinear forcing as in the common-window proof bounds all three quantities, as well as \(\|\widetilde P_d\|\) and the coefficients of \((1+\widetilde Y)e^{-\Delta\widetilde L}-1\), by \(C_1^d\). Since \(|z|\le2k\), the absolute residual of every approximate difference equation is bounded by
\[
 k C_2^D (k^{-\nu/2})^N \le \epsilon_k:=\exp(-k^{p+\nu/2}).                  \tag{6}
\]

## Relaxation and terminal estimates

In the integer window \(J<j\le2J\), formula (10) of the stage proof gives
\[
 J(-\log |A_{j,d}|)\ge c\,J\frac{d(b+d)}{(b+d+J|1-u|)^2}
                   \ge c' k^{p+4\nu}\quad (1\le d\le D).                     \tag{7}
\]
Indeed when \(b\), \(d\), or \(J|1-u|\) dominates, the lower bounds are respectively \(cJ/b,\ cJ,\ c(b+1)/(J|1-u|^2)\). For the third use (4) and \(2\alpha>3p+8\nu\). The factor \(b+1\) here is retained from \(d(b+d)\ge b+1\). The real-part estimate underlying (7) holds at \(b=0\) as well, since \(\Re G\ge0\) and the term \(1\) in \(|1+G|^2-|G|^2\) remains.

Take \(\xi_j=\exp[-c' k^{p+4\nu}\min((j-J)/J,1)]\) for \(j\ge J\). Products of all homogeneous coefficients in degrees at most \(D\) are bounded by \(\xi_j/\xi_i\) from row \(i\) to row \(j\). Also \(\xi_{i-1}\le2\xi_i\) since \(k^{p+4\nu}/J=o(1)\). The weighted comparison (8)--(9) of the common-window proof applies word for word on these rows: with \(\sigma=k^{-5}\),
\[
 \sigma^d |L_{j,d}-\widetilde L_d(j)|\le (C_3k^4)^d(\xi_j+\epsilon_k).
\]
Its only inputs are \(|g|/d\le C k\), the coarse physical bounds \(k(C k)^\ell\), (6), and the common product bound. At \(j\ge2J\), removing \(\sigma^d\) costs \(\exp(O(D\log k))\), negligible relative to both small terms. Using the exact identity \(X=(1+Y)e^{-\Delta L}-1\) as before then yields
\[
             |X_{j,d}|+d|L_{j,d}|/j\le C_4^d
                    \qquad(1\le d\le D,\ 2J+1\le j\le k).                    \tag{8}
\]

For \(j\le2J+1\), if \(b\le k^p\), then \(J=O(k^{2p+4\nu})\) and (3) of the stage proof gives \(d|\gamma_j|S_{j,d}=O(k^{p+2\nu})\). If \(b>k^p\), then \(J=O(b k^{p+4\nu})\). Here \(\Re x_j\ge b(k-j)/[k(b+j)]\ge c b/(b+j)\) and the bound \(dS_{j,d}/j\le9\) yields \(d|\gamma_j|S_{j,d}=O(k^{p+4\nu})\). Both estimates hold for the full low-stage triangle. With their scalar majorant and the uniform degree-one bound \(O(\Lambda)\), the physical low-degree coefficients therefore obey \(A_0 K^{d-1}\) at every stage, where \(A_0=C\Lambda\) and \(K=C k^{p+4\nu}\Lambda\); on the late stages use (8). For \(d>D\) the general kernel \(C\sqrt{k/d}\) costs at most \(C k^\alpha\). The same geometric-plus-quadratic majorant and exact terminal deletion criterion now prove the lemma, since \(p+4\nu<\alpha\).

For (1) split on \(\beta\ge k^{-1/5}\). There the four-thirds theorem gives \(C k^{7/5}\Lambda^{4/3}\). Otherwise take \(q=1/5\) and \(p<1/5\) arbitrarily near \(1/5\) in the lemma; logarithms are absorbed in the given \(\varepsilon\). For \(\beta\le k^{-1/4}\), take \(q=1/4\) and \(p<1/4\) arbitrarily near \(1/4\), yielding \(11/8+\varepsilon\).
