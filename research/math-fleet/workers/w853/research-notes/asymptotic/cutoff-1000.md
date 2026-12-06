# The unrestricted minimum from order 1000

For every \(n\ge1000\) and every permutation \(f\) of the positive path distances fixing zero,
\[
 \log\frac{\operatorname{per}(f(|i-j|))}{\operatorname{per}(|i-j|)}
 \ge \frac{1}{256n^2}\sum_d(f(d)-d)^2.
\]
The paper proof for \(n\ge1200\) was already established. The new small-displacement certificate is valid throughout \(1000\le n\le1500\). As before, \(q=L/n^2\le .065\) is the moving-minor case. The 135-cell Fourier/cycle comparison covers \(.065\le q\le.20\) and the order-1000 capacity ladder covers \(q\ge .18\).

## Natural squared row norms

For \(a_i=nu_i(0)\), \(x_i=(i+1/2)/n\), put \(A=n^{-1}\sum_i a_i^2\), \(F=n^{-1}\sum_i a_i^2(x_i-1/2)^2\). By reflection,
\[
 n\sum_j(S_0)_{ij}^2=a_i^2\{A(x_i-1/2)^2+F\}.
\]
Bound \(A,F\) using the 4096-cell step-profile moments and the interpolation and quadrature estimates in natural-profile/large-displacement-3000.md and cutoff-2000.md. The central second moment of a constant-height cell includes its midpoint value and its positive within-cell variance \(1/(12\cdot4096^2)\). On each cell bound \(a_i\) by its step value plus .00048 times the log-scale correction (multiply the entire sum by \(1/(1-.0001)\)). Take the farther endpoint from \(1/2\) for the squared distance. The exact calculation proves \(A<3.65,\ F<.181,\ n\max_i\sum_j(S_0)_{ij}^2<1.394<1.40\). Use 1.40 instead of 1.78 in the row norm part of the interpolation argument. The entry bound 1.78 still applies wherever a single entry occurs.

## Use a parent minor to control the child midpoint

Work on a parameter interval with the same \(s,l,\alpha,\sigma\) as in cutoff-1200.md and its improved row norm \(\sigma/n\). For deletion depth \(r\), write \(K_r/n\) for a uniform bound on \(|M_r-1|\), \(\gamma_r=n(\Gamma_r-1)\) for the one-index ratio bound, \(h_r/n\) for half the oscillation of the incident-subtracted \(H_r\), and \(b_r/n\) for the absolute midpoint of \(H_r\). Set \(K_0=0\). The full permanent defining \(M_0\) normalizes to 1.

For fixed \(I,J\), choose one column \(j_0\in J\). Laplace expansion of the parent with the \(r-1\) deleted rows \(I\) and columns \(J\setminus\{j_0\}\) gives \(\sum_{a\notin I}S_{aj_0}M_r(a)=M_{r-1}\). The mass \(p=\sum_{a\notin I}S_{aj_0}\) is at least \(p_-=1-(r-1)s/N\). The weighted mean of \(n(M_r-1)\) thus has absolute value at most \(d=(K_{r-1}+(r-1)s)/p_-\). Comparing any member to its weighted mean by the one-index ratio gives
\[
 K_r\le d+\gamma_r(1+d/N).
\]
It also follows that \(K_r\le d+2h_r+rs\), by adding the incident entries back before comparing the oscillation.

The numerator of the mean of \(n H_r\) receives a nonnegative missing-mass term of size at most \((r-1)s\) and a nonpositive incident term of magnitude at most \(r\sigma\), by Cauchy–Schwarz on column products. The two terms have opposite signs. The midpoint differs from the mean by at most the half oscillation, so
\[
 b_r\le h_r+\frac{K_{r-1}+\max((r-1)s,r\sigma)}{p_-}.
\]
Use these midpoint bounds wherever the preceding proof centered the incident-subtracted child. For the unadjusted fifth child the absolute midpoint of \(n(M_5-1)\) is at most \(d_5+h'_5\), where \(h'_5/n\) bounds the half oscillation of \(M_5-1\).

Every pair of stochastic rows has inner product in \([(2-\sigma)/n,\sigma/n]\). Indeed subtract the constant row of entries \(1/n\); the centered squared norms are at most \((\sigma-1)/n\). Thus the difference of the two cross products for each of the \(r-1\) ordinary recovered rows costs at most \(\min(\sigma-\alpha^2,2(\sigma-1))/n\). Use this bound and \(b_{r+1}\) in the exact centered recurrence of cutoff-1200.md. Beginning from the crude depth-12 bounds, eight passes of these valid monotone improvements supply upper bounds at every depth. Each update is rounded outwards and compared with the existing valid bound.

On eight equal interpolation intervals, integrating the spatial polynomial and the exterior charges with these constants gives an adverse factor at most 1.0966466. The endpoint scale square is at least 1.1248006, giving the asserted gap. Run `node natural-row-square.js natural-profile/profile.json` and `node parent-midpoint-ledger.js natural-profile/profile.json`. The remaining unrestricted orders are 21 through 999 at this checkpoint; the full original is still awaiting a Lean proof.
