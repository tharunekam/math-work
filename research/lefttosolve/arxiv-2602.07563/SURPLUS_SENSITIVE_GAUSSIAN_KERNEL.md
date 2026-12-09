# A surplus-sensitive Gaussian kernel and a uniform eleven-eighths exponent

Let \(m\ge n>k\ge2\), \(\beta=(n-k)/n\), \(\Lambda=\log(2k)\), and \(u=kz/(mn)\). The physical matching transform is nonzero throughout \(|u|<1\) if
\[
                 m\ge Ck\Lambda[(k/\beta)^{1/4}+1/\beta].                 \tag{1}
\]
When \(n/k\le L<\infty\), one can replace \(C\Lambda\) by \(C_L\). Combined with [the logarithmic-stage proof](LOG_STAGE_FULL_DISK.md), this gives a single sufficient condition for every feasible short dimension, including \(n=k\):
\[
      \text{for every }\varepsilon>0,\qquad
      m\ge C_\varepsilon k^{11/8+\varepsilon},\qquad m\ge n\ge k\ge2.      \tag{2}
\]
The sides may be transposed. These are full physical unit-disk assertions. The exponent in (2) comes from the closing-surplus regime of the logarithmic-stage proof.

## Retain the surplus in the upper slope

Use the physical finite-log kernel and normalizations of [the five-fourths proof](FIVE_FOURTHS_FULL_DISK.md): \(a_\ell=n\ell/[k(n-k+\ell)]\), \(x_\ell=1-a_\ell u\), \(\gamma_\ell=(a_\ell u/\ell-1/m)/x_\ell\), \(T_{\ell,d}=(1+d\gamma_\ell)^{-1}\), \(A_{\ell,d}=(1-d/\ell)T_{\ell,d}\), and
\[
 S_{j,d}=\sum_{i=d}^j|T_{i,d}|\prod_{\ell=i+1}^j|A_{\ell,d}|.
\]
Use \(S_{j,d}=0\) for \(j<d\). We may ensure \(\theta=k/m\le1/30\) by increasing \(C\). Recall \(|T_{j,d}|\le3,\ S_{j,d}\le9j/d,\ d|\gamma_j|S_{j,d}\le C\sqrt{k/d}\). At \(j\le k/2\), \(\Re x_j\ge1-a_j\ge\beta/2\), so \(d|\gamma_j|S_{j,d}\le C/\beta\). For \(j\ge k/2,\ d>j/2\) the square-root estimate already gives an absolute constant.

Assume \(j\ge k/2,\ 2\le d\le j/2\), and put \(H=k|x_j|+d,\ L_0=\lfloor j/2\rfloor\). Unlike a bound by \(4/k\), the exact upper derivative preserves a factor of \(\beta\):
\[
             a'(s)=\frac{\beta}{k}\left(\frac{n}{n-k+s}\right)^2
                      \le16\beta/k\qquad(k/4\le s\le k).
\]
Hence at \(\ell=j-h\), \(1\le h\le L_0\),
\[
 |x_\ell|\le16(H+\beta h)/k,\qquad
 \Re x_\ell\ge1-a_\ell\ge \beta h/k.
\]
For \(\ell>d\) write \(A_{\ell,d}=x_\ell/(x_\ell+c_\ell)\) with \(c_\ell=(1-\ell/m)d/(\ell-d)\ge d/(2k)\). Thus \(|A_{\ell,d}|^{-2}\ge1+\beta d h/[256(H+\beta h)^2]\). The added quantity is at most one by \(H\ge d\). Using \(\log(1+x)\ge x/2\) there and splitting when \(\beta h=H\) gives, for \(c_0=1/4096\),
\[
 |A_{j-h,d}|\le
 \begin{cases}
  \exp[-c_0\beta d h/H^2],& h\le H/\beta,\\
  \exp[-c_0d/(\beta h)],& h\ge H/\beta .
 \end{cases}                                                          \tag{3}
\]
If \(\ell=d\), the transfer coefficient is zero and satisfies these bounds.

First take \(\beta\le c_0/2\). Then \(P=c_0 d/\beta\ge 2\) for every degree at issue. Let \(N=\lfloor H/\beta\rfloor\), \(\Pi_0=1,\ \Pi_t=\prod_{h=1}^t |A_{j-h,d}|\) for \(1\le t\le L_0\). For \(t\le N\) we have \(\Pi_t\le\exp[-c_0\beta d t(t+1)/(2H^2)]\). The sum of all such bounds is at most \(C H/\sqrt{\beta d}\) by comparison with the Gaussian integral. If \(N<t\le L_0\), retain the accumulated Gaussian estimate at \(N\) *as well as* the power tail. Since \(N\ge H/(2\beta)\), (3) and the harmonic sum imply
\[
          \Pi_t\le e^{-c_0d/(8\beta)}
             \left(\frac{N+1}{t+1}\right)^P.                              \tag{4}
\]
The ensuing sum costs at most \((N+1)/(P-1)\le C H/d\), even discarding the exponential prefactor. Thus \(\sum_{t=0}^{L_0-1}\Pi_t\le C H/\sqrt{\beta d}\).

The exact nonnegative kernel recursion gives
\[
       S_{j-1,d}\le3\sum_{t=0}^{L_0-1}\Pi_t+\Pi_{L_0}\,9k/d .
\]
For \(L_0\le N\), use \(k\le4(L_0+1)\) and the Gaussian estimate to obtain
\[
       (k/d)\Pi_{L_0}\le (C/d)[1+H/\sqrt{\beta d}]\le C H/\sqrt{\beta d}.
\]
For \(L_0>N\), (4) and \(P\ge1\) show
\[
       (k/d)\Pi_{L_0}\le \frac{C H}{\beta d}e^{-c_0d/(8\beta)}
                            \le C'H/\sqrt{\beta d}.
\]
For the last inequality put \(y=d/\beta\) and use
\(e^{-c_0y/8}/\sqrt{\beta d}=\sqrt y\,e^{-c_0y/8}/d\le C\).
This is where keeping the Gaussian prefactor in (4) handles even the least surplus and lowest degrees. Finally the five-fourths proof gives \(d|\gamma_j T_{j,d}|\le13d/H\) and \(S_{j,d}=|T_{j,d}|[1+(1-d/j)S_{j-1,d}]\), so
\[
           d|\gamma_j|S_{j,d}\le C\sqrt{d/\beta}\qquad(j\ge k/2).
\]
With the square-root bound \(C\sqrt{k/d}\), the geometric mean costs \(C(k/\beta)^{1/4}\). For the other rows use \(C/\beta\) as above.

For \(\beta>c_0/2\), the previous five-fourths estimate \(C[(k/\beta)^{1/4}+\Lambda/\beta^2]\) is itself bounded by \(C'[(k/\beta)^{1/4}+1/\beta]\), using \(\Lambda\le C''k^{1/4}\) and the absolute lower bound for \(\beta\). We have therefore obtained the required response uniformly in every degree \(2\le d\le j\) and every stage. The \(d S_{j,d}/j\) part costs at most nine. The physical finite-log majorant and terminal labelled-set deletion in the five-fourths proof now give (1); degree one costs \(O(\Lambda)\), or \(O_L(1)\) when \(n/k\le L\), exactly as in that proof.

For (2), if \(\beta\ge k^{-1/4}\), equation (1) applies already at \(C k^{21/16}\Lambda\), since \(1/\beta\le k^{1/4}\) and \((k/\beta)^{1/4}\le k^{5/16}\). For \(0\le\beta\le k^{-1/4}\) use the proved \(11/8+\varepsilon\) near-saturation case of the logarithmic-stage lemma. The strict power separation \(21/16<11/8\) absorbs the logarithm on the first region. This proves the all-surplus assertion.
