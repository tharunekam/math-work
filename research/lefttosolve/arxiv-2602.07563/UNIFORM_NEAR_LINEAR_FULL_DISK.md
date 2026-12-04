# A uniform \(k\log^2 k\log\log k\) sufficient dimension for the full disk

There is an absolute \(C\) such that for all integer \(m\ge n\ge k\ge2\), setting \(\Lambda=\log(2k)\), the unconditioned physical matching transform is nonzero everywhere in \(|u|<1\), \(u=kz/(mn)\), if
\[
                          m\ge Ck\Lambda^2\log(2\Lambda).                      \tag{1}
\]
The dimensions can be transposed. The new estimate in this note is a full-disk condition for positive small shorter-side surplus \(\beta=(n-k)/n\), with absolute constants:
\[
             0<\beta\le\beta_*,\quad m\ge C k\beta^{-3/2}.                    \tag{2}
\]
Here \(\beta_*>0\) is a sufficiently small absolute constant. This improves the positive-surplus part of [the uniform polylogarithmic proof](UNIFORM_POLYLOG_FULL_DISK.md); [the enlarged straightened range](STRAIGHTENED_SURPLUS_RANGE.md) handles the final small-surplus interval in (1).

## The insertion tail has strictly summable decay at small surplus

Use the normalized rates and the exact endpoint selection identity of the preceding proofs. Write \(\delta=1-u,\ a=k\delta,\ K=1+|a|,\ \tau=k/m\). Work in \(|u|<1,\ |\delta|\le\beta/16,\ \tau\le1/16\). For a nonincreasing sequence of background counts \(p_e\), write
\[
 \lambda_e=\beta e+(1-e/k)a,\quad w_e=u-\tau(1-e/n),\quad
 X_e=\lambda_e/w_e+p_e,\quad D_e(p_e)=X_e/(X_e+1),\quad
 M_j(p)=\prod_{e<j}D_e(p_e).
\]
The uniform proof already gives \(\Re w_e\ge7/8\), \(c\le|w_e|\le C\), \(|\lambda_e+h w_e|\ge c(|a|+\beta e+h)\) for \(h\ge0\), and \(|D_e(h)|^2\le1+C/k\). In particular every subproduct is bounded by an absolute constant.

We claim that
\[
                         \sum_{j=1}^k |M_j(p)|
                                  \le C(K+p_0)/\sqrt{\beta}.                  \tag{3}
\]
Let \(E=\lceil C_0(K+p_0)/\sqrt\beta\rceil\). For \(e\ge E\),
\[
                 \Re X_e\ge c_0\beta e+p_e,\qquad
                 |X_e+1|^2\le C_1[(\beta e)^2+|a|^2+p_e^2+1].                \tag{4}
\]
For the first inequality use \(\Re\lambda_e\ge\beta e\) and \(|\Im\lambda_e\,\Im w_e|\le |a|\beta/16\), then take \(C_0\) large enough to absorb this error in \(\beta e\). The second follows by the triangle inequality and the uniform bound on \(1/w_e\). All constants in (4) can be chosen independently of \(C_0\) beyond a fixed lower bound.

The four terms in the second inequality of (4) are bounded, respectively, by \(\beta_*\beta e^2,\ \beta e^2/C_0^2,\ e p_e/C_0,\ e/C_0\). The last three use \(e\ge E\), \(\beta\le1\). Thus choosing \(\beta_*>0\) small and \(C_0\) large gives
\[
             |X_e+1|^2\le \tfrac14\,e(1+2\Re X_e).
\]
It follows that \(|D_e(p_e)|^2=1-(1+2\Re X_e)/|X_e+1|^2\le1-4/e\). Therefore \(|D_e(p_e)|\le \exp(-2/e)\). From \(E\) onwards the prefix product is at most \(C(E/j)^2\); before \(E\) use the uniform subproduct bound. Summing proves (3), including when \(E\ge k\).

## Apply the connected expansion and cover all surplus fractions

The site endpoint activities have row and column sums at most \(C\tau\). With (3) in the insertion-order bound, the full selection polynomial on \(|t|\le2\) has
\[
 |Z(t)|\le\exp[C\tau\beta^{-1/2}K],\quad
 |Z(1)-1|\le\exp[C\tau\beta^{-1/2}K]-1,\quad
 \sum_i r_i^*\le C\tau\beta^{-1/2}K,\quad \max_i r_i^*\le C\tau.
\]
As in the uniform proof \(r_i^*\) is the total singleton mass of site \(i\). Its Boolean interaction estimate (6) is unchanged: at \(K_*=\beta K\) above an absolute constant, \(|H_T|\le C^r(r-2)!/K_*^{r-1}\) for \(2\le r=|T|\le\epsilon K_*\). Set \(h=\tau\beta^{-3/2}\); the total singleton mass and logarithmic absolute growth are at most \(ChK_*\). These are precisely the inputs to its truncated connected-polymer argument. With \(h\) sufficiently small, the size-\(\lfloor\epsilon K_*\rfloor\) partition has modulus at least \(e^{-ChK_*}\), and the true value at \(t=1\) differs by at most \(2^{-\lfloor\epsilon K_*\rfloor}e^{ChK_*}\). For bounded \(K_*\), the elementary \(|Z(1)-1|<1\) estimate applies by the same choice after adjusting constants. This gives nonvanishing throughout the cap at (2).

Outside the cap the general finite-log response is at most \(C/\beta\) by \(dS_{j,d}/j\le9\) and \(|x_j|\ge|1-u|/4\). Degree one is bounded by an absolute constant for \(\beta\le\beta_*\le1/2\), since \(n/k\le2\) in the [bounded-aspect degree-one argument](FIVE_FOURTHS_FULL_DISK.md). The true terminal deletion therefore needs only \(m\ge C k/\beta\) there, proving (2).

For (1), the enlarged straightened-range theorem proves the full disk whenever \(\beta\le c/[\Lambda\log(2\Lambda)]\) at the stated long-side threshold, including \(\beta=0\). Between that cutoff and \(\beta_*\), (2) needs at most \(C k[\Lambda\log(2\Lambda)]^{3/2}\le C' k\Lambda^2\log(2\Lambda)\), because \(\log(2\Lambda)\le C\Lambda\). For \(\beta\ge\beta_*\), the uniform positive-surplus estimate \(C k\Lambda\beta^{-3}\) already suffices. These bounds use fixed absolute constants at every rank.
