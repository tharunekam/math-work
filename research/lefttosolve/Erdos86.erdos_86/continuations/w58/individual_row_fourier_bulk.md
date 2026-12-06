# Fourier mass in the interior degrees of individual cube rows

Let \(f_i(x)\in\{0,1\}\) indicate whether the \(i\)-edge at \(x\) is retained in a spanning subgraph of \(Q_n\), so \(f_i(x+e_i)=f_i(x)\). Directions and vertices below are uniform over a fixed set \(T\) of \(m\ge2\) directions and the whole cube. Write \(X_i=2f_i-1\), \(p_i=\mathbb Ef_i\) and
\[
 \mu=\frac1m\sum_{i\in T}(2p_i-1)_+,\qquad
 t_{i,A}=\frac{|A\cap (T\setminus\{i\})|}{m-1}.
\]
The Walsh coefficients are normalized using the uniform law on all \(n\) coordinates. Define
\[
 B_T=\frac1m\sum_{i\in T}\sum_{A\subseteq[n]}
           t_{i,A}(1-t_{i,A})\,|\widehat X_i(A)|^2.
\]
If \(\delta_T\) is the fraction of geometric squares on pairs of axes from \(T\) with all four edges present, then
\[
 \boxed{(2m-3)B_T+(m-1)\delta_T\ \ge\ \mu (m\mu-1)_+.}                 \tag{1}
\]
For a square-free graph the defect \(\delta_T\) vanishes. The estimate is simultaneous over all \(T\), including proper subsets of the ambient axes, and needs no assumption that the graph maximizes density.

## A vertex inequality

For each \(i\in T\) put
\[
 h_i(x)=\frac1{m-1}\sum_{j\in T\setminus\{i\}}f_i(x+e_j),\quad
 w_i(x)=f_i(x)h_i(x),\quad
 Z_x=\frac1m\sum_i w_i(x),\quad
 Q_x=\frac1m\sum_i w_i(x)(1-h_i(x)).
\]
Let \(F_x\) be the number of unordered pairs of axes of \(T\) whose square at \(x\) is full. Fix \(x\). If \(w_iw_j>0\), both edges of types \(i,j\) at \(x\) are present. Unless their square is full, the opposite parallel \(i\)-edge or \(j\)-edge is missing. Charge \(w_iw_j\) to the corresponding row, using one of them if both edges are missing. Its value is at most \(w_i\) when charged to row \(i\). That row has exactly \((m-1)(1-h_i)\) possible missing opposite edges. A full square costs at most one because \(0\le w_i,w_j\le1\). Thus
\[
 \sum_{i<j} w_iw_j\le(m-1)\sum_i w_i(1-h_i)+F_x.
\]
The Boolean identity \(w_i^2=w_i-w_i(1-h_i)\) now gives the pointwise bound
\[
 (2m-3)Q_x+\frac{2F_x}m\ge mZ_x^2-Z_x.                              \tag{2}
\]
Set \(z=\mathbb E_x Z_x\). The average of \(2F_x/m\) equals \((m-1)\delta_T\), since each of the geometric squares is counted at all four of its corners. Also \(z\ge\mu\), as \(\mathbb E f_i(x)f_i(x+e_j)\ge(2p_i-1)_+\) for every \(j\ne i\). Hence
\[
 (2m-3)\mathbb E Q_x+(m-1)\delta_T
 \ge mz^2-z+m\operatorname{Var}(Z_x).
\]
If \(m\mu\ge1\) then \(mz^2-z\ge m\mu^2-\mu\); otherwise the right side required in (1) is zero.

## Fourier readback and implications

The averaging operator \(P_{T,i}\) that flips a uniform bit in \(T\setminus\{i\}\) has eigenvalue \(1-2t_{i,A}\) on the character indexed by \(A\). As \(2h_i-1=P_{T,i}X_i\) and \(X_i^2=1\), Parseval gives
\[
 \mathbb E_x h_i(1-h_i)
 =\frac{1-\mathbb E_x(P_{T,i}X_i)^2}{4}
 =\sum_A t_{i,A}(1-t_{i,A})|\widehat X_i(A)|^2.
\]
Consequently \(B_T\ge\mathbb E Q_x\), proving (1).

Along any sequence of square-free graphs with \(m\to\infty\) and \(\liminf\mu\ge a>0\), one has \(\liminf B_T\ge a^2/2\). For \(0<c<1/2\), the average squared row Fourier mass on \(c\le t_{i,A}\le1-c\) therefore has lower limit at least
\[
 \max\!\left(0,\frac{a^2/2-c(1-c)}{1/4-c(1-c)}\right).
\]
Here the total squared mass for each signed row is one. If the normalized Fourier degrees of the rows concentrate near the two endpoints and \(\delta_T\to0\), then \(\mu\to0\). This permits rowwise mixtures of characters near both endpoints and unbounded Fourier support. It controls the individual rows, including signs that cancel in the average degree function. The restricted first-moment influence estimate in *mutual_direction_influence.md* and the spectrum of the averaged degree in *extremal_degree_spectrum.md* concern different quantities.

The finite replay tests (2), the full-square defect, the covariance lower bound on \(z\), the exact Walsh identity and (1) on all graphs through dimension three and every eligible subset of axes. These necessary conditions alone leave the unrestricted Erdős 86 conjecture open.


## Unequal direction weights

Let \(\pi_i\) be nonnegative weights summing to one, with \(\max_i\pi_i<1\). Conditional on marking direction \(i\), use partner probabilities \(\pi_j/(1-\pi_i)\) for \(j\ne i\) in the definition of \(h_i\). For each row use \(t_{i,A}=\sum_{j\in A\setminus\{i\}}\pi_j/(1-\pi_i)\) and put \(B_\pi=\sum_i\pi_i\sum_A t_{i,A}(1-t_{i,A})|\widehat X_i(A)|^2\). Write \(\mu_\pi=\sum_i\pi_i(2p_i-1)_+\). Let \(\delta_\pi\) be the probability that two independent directions drawn with law \(\pi\) are distinct and form a full square at a uniform root. Then
\[
 2B_\pi+\delta_\pi\ge\mu_\pi(\mu_\pi-\|\pi\|_\infty)_+.
\]
To see this, put \(Z_x=\sum_i\pi_i w_i(x)\) and let \(F_{\pi,x}\) be the sum of \(\pi_i\pi_j\) over unordered full pairs. Applying the same charge to \(\pi_i\pi_j w_iw_j\) and expanding the square gives
\[
 Z_x^2\le \sum_i\pi_i^2w_i+
 \sum_i\pi_i(2-3\pi_i)w_i(1-h_i)+2F_{\pi,x}.
\]
The first sum is at most \(\|\pi\|_\infty Z_x\); the second is at most \(2\sum_i\pi_i h_i(1-h_i)\) even when some coefficient is negative. The weighted averaging operator again has Walsh eigenvalue \(1-2t_{i,A}\). Average over \(x\), then use Jensen and \(\mathbb E Z_x\ge\mu_\pi\). Thus a distribution on directions with vanishing maximum atom obeys the same asymptotic half bound whenever its individual row spectra concentrate near the two endpoints. Formula (1) retains the sharper finite constant at uniform weights.
