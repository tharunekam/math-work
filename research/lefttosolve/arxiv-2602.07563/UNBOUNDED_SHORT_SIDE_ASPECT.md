# A linear aspect condition with no upper bound on the shorter side

For every \(\epsilon>0\) there is \(C_\epsilon<\infty\) such that for every nonsaturated board with
\[
                         n\ge(1+\epsilon)k,\qquad m\ge C_\epsilon n,
\]
the physical transform has no zero in the full disk \(|u|<1\). The dimensions may be transposed. This removes the upper bound on \(n/k\) in [the fixed shorter-side aspect theorem](LINEAR_NONSATURATED_FULL_DISK.md) at the indicated long-to-short ratio.

Use [the uniform endpoint construction](UNIFORM_POLYLOG_FULL_DISK.md) with \(\beta=(n-k)/n\ge\beta_0=\epsilon/(1+\epsilon)\), \(\tau=k/m\), \(\delta=1-u\), \(K=1+k|\delta|\), and \(\Delta=(1-\beta)-\tau>0\). In its fixed cap \(|\delta|\le\beta_0/16\), retain the positive excess in the real normalized price:
\[
 \Re w_e=\Re u-\tau(1-e/n)\ge\beta+\Delta-|\delta|.
\]
As in that proof, for \(e\ge E=\lceil C_{\beta_0}(K+p_0)\rceil\),
\[
 \log|1+1/X_e|
   \ge [1+\Delta/\beta-|\delta|/\beta]/e-C_{\beta_0}(K+p_0)/e^2 .
\]
The quadratic remainder has bounded sum, and the harmonic loss from \(|\delta|/\beta\) is bounded because \(E\ge k|\delta|\) and \(|\delta|\log(1/|\delta|)\) is bounded. The conditional endpoint moments obey
\[
 |M_j(p)|\le C_{\beta_0}\min\{1,(E/j)^{1+\Delta/\beta}\},\qquad
 \sum_j|M_j(p)|\le C_{\beta_0}(K+p_0)(1+\beta/\Delta).
\]
Constants remain uniform as \(\beta\uparrow1\). The singleton and insertion-order estimates thus cost \(h=C_{\beta_0}\tau(1+\beta/\Delta)\) times \(K\); the Boolean interaction estimate costs only a fixed factor depending on \(\beta_0\). The truncated-polymer deletion and coefficient matching prove cap nonvanishing if \(h\) is sufficiently small. Since \(\tau\le n/m\) and \(\tau\beta/\Delta=\beta n/(m-n)\), this holds at the stated threshold.

Outside the fixed cap, \(|x_j|\ge|\delta|/4\) bounds \(m|\eta_j|\) and \(j|\gamma_j|\) by \(C_{\beta_0}\). For degree one the exact finite-log recursion is \(L_{j,1}=A_{j,1}L_{j-1,1}+T_{j,1}m\eta_j\); the uniform bounds \(|A_{j,1}|\le1,\ |T_{j,1}|\le3\) give \(|L_{j,1}|\le C_{\beta_0}j\), and hence \(|X_{j,1}|=|\gamma_j L_{j,1}-m\eta_j|\le C_{\beta_0}\). In higher degrees \(dS_{j,d}/j\le9\) bounds the response by \(C_{\beta_0}\). The physical finite-log majorant and terminal deletion already prove the full complement at \(m\ge C_{\beta_0} k\). This completes the asserted union.
