# A uniform full-disk threshold within a polylogarithmic factor of linear

Let \(m\ge n\ge k\ge2\) be integers, \(\beta=(n-k)/n\), \(\Lambda=\log(2k)\). With absolute constants, the literal physical matching transform is nonzero everywhere on \(|u|<1\), \(u=kz/(mn)\), whenever
\[
                         m\ge C k\Lambda^{13}.                               \tag{1}
\]
The dimensions may be transposed. More precisely, at every positive surplus fraction it suffices that
\[
                         m\ge C k\Lambda\,\beta^{-3}.                        \tag{2}
\]
The quantitative estimate below handles \(0<\beta<1\) without an upper bound on \(n/k\). For \(\beta\le\Lambda^{-4}\) the separate [straightened finite-row theorem](STRAIGHTENED_FINITE_ROW.md) gives the entire disk already at \(Ck\Lambda^4\). These two regions yield (1). The proof still requires a growing long-to-short-rank ratio in its uniform conclusion.

## Uniform conditional moments after rescaling time

Use the exact selection polynomial \(Z(t)\), endpoint weights \(\alpha_{ij}\), and Boolean finite-difference construction of [the linear fixed-aspect proof](LINEAR_NONSATURATED_FULL_DISK.md). For (2) assume \(\tau=k/m\le1/16\) and a cap \(|\delta|=|1-u|\le\beta/16\), \(|u|<1\). Divide all rates there by \(n/k\). With \(a=k\delta,\ K=1+|a|\), these rates become
\[
   \lambda_e=\beta e+(1-e/k)a,\quad v=u,\quad
   r_e=\tau(1-e/n),\quad w_e=v-r_e,\qquad 0\le e<k .
\]
The selection factors in the physical partition are unchanged by this division. In particular both the maximum row and column sums of \((|\alpha_{ij}|)\) are at most \(C\tau\) with an absolute \(C\): now \(\Re w_e\ge7/8,\ |w_e|,|v|=O(1)\), adjacent \(r_e\) differ by \(\tau/n\le1/m\), and \(1/|z_0|=|w_0/v|=O(1)\).

The estimates below have absolute constants. The cap gives \(\Re a\ge0,\ |a|\le\beta k/16\). If \(e\le k/2\), nonnegative real-part alignment gives \(|\lambda_e|\ge c(|a|+\beta e)\); if \(e\ge k/2\), use \(\Re\lambda_e\ge\beta e\) and \(|a|\le\beta e/8\). Since \(|\arg w_e|\le1/8\), it follows that
\[
                  |\lambda_e+h w_e|\ge c(|a|+\beta e+h),\qquad h\ge0.        \tag{3}
\]
Also \(\Re(\lambda_e\overline{w_e})\ge-|a|^2/k\ge-C|\lambda_e|^2/k\). Thus \(D_e(h)=(\lambda_e+h w_e)/(\lambda_e+(h+1)w_e)\) satisfies \(|D_e(h)|^2\le1+C/k\), exactly as in the fixed-aspect proof. All subproducts of these factors have uniformly bounded modulus.

For a nonincreasing background of counts \(p_e\), the possible new endpoint factors \(M_j(p)=\prod_{e<j}D_e(p_e)\) satisfy
\[
 \max_j|M_j(p)|\le C,\qquad \sum_{j=1}^k |M_j(p)|
                          \le C\beta^{-2}\Lambda(K+p_0).                      \tag{4}
\]
Here is the part that permits \(\beta\) to approach one as well as zero. Set \(E=\lceil C_0(K+p_0)/\beta^2\rceil\), with \(C_0\) large. If \(e\ge E\) and \(X_e=\lambda_e/w_e+p_e\), then
\[
  1/X_e=\frac{w_e}{\beta e}+O\left(\frac{K+p_0}{\beta^2e^2}\right).
\]
This follows by comparing \(\lambda_e+p_e w_e\) with \(\beta e\), whose difference is \(O(K+p_0)\), and using (3). As \(\tau\le k/n=1-\beta\), we have \(\Re w_e\ge\beta-|\delta|\). Also \(|1/X_e|\le C/(\beta e)\). The logarithm expansion at \(1\) now yields
\[
 \log|1+1/X_e|\ge \frac{1-|\delta|/\beta}{e}
                         -\frac{C(K+p_0)}{\beta^2 e^2}.
\]
Summing the last term from \(E\) costs \(O(1)\). The loss from the numerator \(|\delta|/\beta\) in the harmonic slope is also \(O(1)\): if \(E\le k\) and \(\delta\ne0\), then \(k/E\le\beta^2/|\delta|\) and
\((|\delta|/\beta)\log(k/E)\le\beta\sup_{0<x\le1} x\log(1/x)\le1\). The harmless endpoint of the discrete harmonic sum costs another absolute constant. Consequently \(|M_j(p)|\le C E/j\) for \(j>E\). For \(j\le E\) use the subproduct bound. This proves (4), including \(E>k\).

Counting all insertion orders as in the fixed-aspect proof gives, for \(|t|\le2\),
\[
  |Z(t)|\le\exp[C\tau\beta^{-2}\Lambda K],\qquad
  |Z(1)-1|\le\exp[C\tau\beta^{-2}\Lambda K]-1,                              \tag{5}
\]
when \(C\tau\beta^{-2}\Lambda\) is sufficiently small. The original empty-background singleton masses \(r_i^*=\sum_{j\le i}|\alpha_{ij}M_j(0)|\) satisfy \(\max_i r_i^*\le C\tau,\ \sum_i r_i^*\le C\tau\beta^{-2}\Lambda K\).

## Truncate the connected expansion at the surplus-dependent order

Put \(K_*=\beta K\) and \(h=\tau\beta^{-3}\Lambda\). Thus (5) grows at most as \(\exp(Ch K_*)\), and \(\sum_i r_i^*\le Ch K_*\). If \(K_*\) is larger than a fixed absolute constant, then \(|a|\ge K/2\). For \(2\le r\le\epsilon K_*\) the interaction \(H_T\) of a set \(T\) of \(r\) fixed endpoints in the Boolean expansion has
\[
 |H_T|\le C^r(r-1)!\sum_{e\ge0}(|a|+\beta e)^{-r}
       \le \frac{C_1^r(r-2)!}{\beta K^{r-1}}
       \le \frac{C_1^r(r-2)!}{K_*^{r-1}}.                                    \tag{6}
\]
Indeed apply (3) to the repeated difference of the logarithm as in the fixed-aspect proof and bound the sum by its first term and the decreasing integral. The first term obeys the same bound since \(r\le K\) and \(\beta\le1\).

Now choose \(N=\lfloor\epsilon K_*\rfloor\) for a sufficiently small absolute \(\epsilon>0\). The connected hypergraph bound (8) of the fixed-aspect proof applies verbatim with \(K_*\) in place of \(K\), by (6); its constants are absolute. For \(|S|=l\le N\), the rooted polymer activity bound is therefore
\[
                    \sum_{S\ni i,\ |S|=l}|w(S)|
                       \le C r_i^*(C'h)^{l-1}.
\]
Here the other \(l-1\) singleton masses sum to at most \((ChK_*)^{l-1}/(l-1)!\), cancelling the \(K_*^{1-l}\) of connectedness. If \(h\) is sufficiently small, site deletion gives \(\exp[-ChK_*]\le |Y(t)|\le\exp[ChK_*]\) on \(|t|\le2\) for the size-\(N\) disjoint-polymer partition. Its agreement with \(Z\) through degree \(N\), (5), and the maximum principle give
\[
       |Z(1)-Y(1)|\le 2^{-(N+1)}\,2e^{ChK_*}<e^{-ChK_*}
\]
for all \(K_*\) above a fixed absolute constant. For bounded \(K_*\) use \(|Z(1)-1|<1\) from (5), decreasing the absolute upper bound on \(h\) once more. Hence the physical endpoint is nonzero in this cap at the threshold (2).

On the rest of the physical disk, \(|x_j|=|1-a_j u|\ge|1-u|/4\), where \(0\le a_j\le1\) is the physical stage price. The physical response from [the finite-log kernel](FOUR_THIRDS_FULL_DISK.md) satisfies \(d S_{j,d}/j\le9\). Hence \(d|\gamma_j|S_{j,d}\le C/|1-u|\le C/\beta\); degree one costs \(O(\Lambda)\). Its scalar majorant and exact terminal deletion already give nonvanishing at \(m\ge Ck\Lambda/\beta\), which follows from (2). This closes the entire disk and proves the two threshold assertions.
