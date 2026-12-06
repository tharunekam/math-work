# Uniform accuracy of the signed minor test

Let \(D_{ij}=|i-j|\) on \(0,\ldots,n-1\), let \(A_{ij}=f(|i-j|)\) for a permutation of the positive bands, and write \(P=\operatorname{per}A,\ P_0=\operatorname{per}D\). Put
\[
 \delta_d=f(d)-d,\quad U=\sum_{\delta_d>0}\delta_d=\sum_{\delta_d<0}|\delta_d|,
 \qquad L=\sum_d\delta_d^2 .
\]
Use the entrywise matrices \(V=(A-D)_+\), \(W=(D-A)_+\), \(H=D+V=A+W\). Let \(c_{r,s}\) be the coefficient of \(X^rY^s\) in \(\operatorname{per}(D+XV+YW)\). For even \(m\ge2\) define \(B_m=\sum_{r,s<m}(-1)^s c_{r,s}\).

**Finite error estimate.** For \(n\ge8m+16\),
\[
              0\le 1-B_m/P
              \le (1+e^\lambda)\lambda^m/m!,\qquad
                     \lambda=512U/n .
\]
The small parameter depends on the changes in band labels; the positions of the affected bands can be arbitrary.

**Insertion and marking.** Every row and column of \(A\) contains at most \(2\lceil n/8\rceil-1\le n/4+1\) entries below \(n/8\): the zero occurs once, and every positive label at most twice. This count also holds for any matrix \(G\) with \(A\le G\le H\), and all entries are at most \(n\). Inside any submatrix with at most \(m-1\) deleted rows and columns, take a matching missing one further row \(i\) and column \(j\), and insert them by replacing \(u\to\sigma(u)\) with \(u\to j,\ i\to\sigma(u)\). There are at least \(n-m\) candidate rows, of which at most \(n/2+2\) have one new entry below \(n/8\). At least \(n/4\) work, each with weight gain at least \(n/64\) relative to a positive matching. The result identifies \(u\) as the preimage of \(j\). Thus each one-step child permanent is at most \(256/n^2\) times its parent. In particular if a nonnegative marking weight \(Z\) is supported on positive entries of \(G\), the expected \(m\)th elementary symmetric sum of the marked ratios \(Z_{i,\sigma(i)}/G_{i,\sigma(i)}\), under the law normalized by \(\operatorname{per}G\), is at most
\[
                    \frac1{m!}\left(\frac{256}{n^2}\sum_{ij}Z_{ij}\right)^m .
\]
Expand the elementary symmetric sum over compatible unordered sets of \(m\) marked edges, cancel the selected matrix entries, and iterate the child bound. Each of \(V,W\) has total weight at most \(2nU\).

**Truncation.** On a fixed derangement write \(p=\prod(1+v_i)\), \(q=\prod(1-w_i)\), where \(v_i=V_{i,\sigma(i)}/D_{i,\sigma(i)}\) and \(w_i=W_{i,\sigma(i)}/D_{i,\sigma(i)}\). Let \(p_<,q_<\) denote their elementary expansions through degree \(m-1\). Then \(p_<\) is nonnegative and \(q_<\le q\) by odd Bonferroni. Split the loss into \((p-p_<)q+p_<(q-q_<)\).

After weighting the first part by the original matching weight, its ratio to the new matching weight is the probability of at least \(m\) successes among independent marks with probabilities \(v_i/(1+v_i)\). Its sum is bounded by \(P\lambda^m/m!\), using the marking estimate on \(G=A,Z=V\). For the second part \(p_<\le p\) and \(q-q_<\le e_m(w)\) by the next (even) Bonferroni truncation. The original matching weight times \(p\) is its \(H\)-weight; on decreasing cells \(H=D\). This part is bounded by \(\operatorname{per}(H)\lambda^m/m!\), using \(G=H,Z=W\). Finally integrate the logarithmic derivative of \(\operatorname{per}(A+tW)\) for \(0\le t\le1\). The one-step child bound and \(\sum W_{ij}\le2nU\) yield \(\operatorname{per}H/P\le e^\lambda\), proving the claim.

## Consequences using the existing eventual gap

The previous W853 notes imply uniformly for every band permutation at all sufficiently large orders that
\[
                         \log(P/P_0)\ge L/(64n^2).
\]
For clarity, when \(L\ge256n^2\) the finite Gaussian comparison gives \((3/64)L/n^2-(20/19)\log20\), which suffices. For \(L\le256n^2\) the endpoint scaled matrices have uniformly bounded nuclear norms, entries \(O(1/n)\) and a uniform spectral gap. The first-order expansion and the determinant-stability result therefore give \(\log(P/P_0)\ge (3/64)L/n^2-O(L/n^3+1/n)\). This implies the displayed estimate when \(L\ge M n\) for a sufficiently large absolute \(M\) and \(n\) sufficiently large. At \(2\le L\le M n\) the analytic-tube estimate in eventual-strict-minimization.md gives errors \(O(L/n^3+\sqrt L/n^{5/2}+\sqrt L/n^3)=o(L/n^2)\) uniformly. The identity has \(L=0\). These arguments provide no explicit starting order.

* Every sequence of transpositions exchanging \(d<e\) with \(e-d=o(n)\) satisfies \(B_4>P_0\) eventually, even for bands far above the midpoint. Indeed \(U=e-d,\ L=2U^2\), so the relative truncation error is \(O((U/n)^4)=o(L/n^2)\).
* One fixed truncation order works for **all** transpositions at once at sufficiently large \(n\). For example take \(m=4096\). Since \(U/n\le1\), the loss is at most \((1+e^{512})512^m/m!\,(U/n)^2\). From \(m!\ge(m/e)^m\) and \(512e/m<1/2\), its coefficient is below \(1/33\). Meanwhile \(1-P_0/P\ge(L/n^2)/(64+L/n^2)\ge (U/n)^2/33\). This is an existence and uniformity statement. The resulting degree is much too large for routine computation.
* For **every permutation of the first \(h\) bands** one fixed even \(m\ge4\) suffices eventually if \(h=o(n^{(m-2)/(2m-3)})\). Here \(U\le h^2,\ U^2\le hL,\ L\le h^3\). The error relative to \(L/n^2\) is bounded by a constant times \(h^{2m-3}/n^{m-2}\). In particular the practical \((3,3)\) signed test handles every permutation of the first \(h=o(n^{2/5})\) bands at all sufficiently large orders.

The finite error estimate is independent of the analytic comparison. The signs asserted in the last three bullets use the earlier global asymptotic gap; they provide exact finite tests and do not close the unquantified finite gap in the original all-orders problem.
