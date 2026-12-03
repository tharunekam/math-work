# A sharp harmonic bound for accumulated marked losses

Research date: 2026-11-30 UTC. This is a separate consequence of the frozen actual-cutoff compensation proof, SHA256 1461be3667626b6bde4ce2f35264d6e588fc73899e9f3901ead0228bac044474. That source is unchanged. This addendum proves a quantitative bound and states its remaining conditional use; it makes no general sign, novelty, or Lean claim.

## 1. Exact budget to be bounded

Fix an odd positive integer \(u\), an integer \(j\ge1\), and

\[
n_k=2^k u\quad(1\le k\le j),\qquad n=n_j.
\]

Let \(R_k\) be the odd-modulus no-upper-half-prime-part remainder from Section 6 of the input. Put \(a_0=A_u\), and define the nonnegative marked-loss budget at level \(k\) by

\[
N_k=\sum_{\substack{n_k/2<p\le n_k\\p\ {\rm odd\ prime}}}
\frac{W_{n_k-p+1}^-}{p(p+1)}.
\]

The established lower bound is

\[
e_n\ge R_j+\frac1{3n}\sum_{k=1}^{j-1}n_kR_k
-\frac{uA_u}{3n}
-\left(N_j+\frac1{3n}\sum_{k=1}^{j-1}n_kN_k\right).
\tag{1}
\]

All denominators and the odd-degree boundary are inherited from the reviewed two-adic transfer. Here \(x^-=\max(0,-x)\).

## 2. Harmonic aggregation theorem

**Theorem.** For every such dyadic endpoint,

\[
\boxed{
N_j+\frac1{3n}\sum_{k=1}^{j-1}n_kN_k
\le\frac2n\sum_{\substack{2\le N\le n/2\\N\ {\rm even}}}
\frac{W_N^-}{N}.}
\tag{2}
\]

This is a bound on the sum of all actual prime-indexed negative budgets, not an assumption about the signs or growth of \(W_N\).

To prove it, interchange the finite sums. Fix an even \(N\) with \(2\le N\le n/2\). At level \(k\), the only possible associated prime is

\[
p_k=n_k-N+1.
\]

It contributes only if it is an odd prime with \(n_k/2<p_k\le n_k\). Since \(n_k\) is even, this entails \(N\le n_k/2\). Let \(k_0\) be the least integer in \(1,\ldots,j\) with \(n_{k_0}\ge2N\).

The coefficient \(c_{n,u}(N)\) of \(W_N^-\) in the left side of (2) is therefore at most

\[
c_{n,u}(N)
\le \frac4{n^2}
+\frac4{3n}\sum_{k=k_0}^{j-1}\frac1{n_k}.
\tag{3}
\]

Indeed, \(p_k>n_k/2\) implies \(1/[p_k(p_k+1)]\le4/n_k^2\). We may include every level \(k\ge k_0\), regardless of whether its candidate is prime, because all quantities being bounded are nonnegative.

The finite geometric sum is exact:

\[
\sum_{k=k_0}^{j-1}\frac1{n_k}
=\frac2{n_{k_0}}-\frac2n.
\tag{4}
\]

The formula includes \(k_0=j\), when both sides are zero. Using \(n_{k_0}\ge2N\), equations (3)--(4) give

\[
\begin{aligned}
c_{n,u}(N)
&\le\frac4{3nN}+\frac4{3n^2}\\
&\le\frac2{nN},
\end{aligned}
\tag{5}
\]

where the last inequality is \(2N\le n\). Multiplying by \(W_N^-\ge0\) and summing proves (2). The sharper first line of (5), or the expression with the actual \(n_{k_0}\), may be retained when useful.

## 3. A single explicit accumulated sufficient inequality

Combining (1) and (2) yields

\[
\boxed{
3n e_n\ge
3nR_j+\sum_{k=1}^{j-1}n_kR_k-uA_u
-6\sum_{\substack{2\le N\le n/2\\N\ {\rm even}}}
\frac{W_N^-}{N}.}
\tag{6}
\]

Consequently the concrete sufficient inequality is

\[
\boxed{
3nR_j+\sum_{k=1}^{j-1}n_kR_k
\ge uA_u+
6\sum_{\substack{2\le N\le n/2\\N\ {\rm even}}}
\frac{W_N^-}{N}.}
\tag{7}
\]

Unlike the exact prime-indexed budget, the right side of (7) contains each smaller marked degree only once and has no prime-indicator conditions. This simplification sacrifices sharpness at a particular endpoint; it does not introduce a sign premise. Negative individual dyadic defects, signed remainders, and negative complete marked sums are permitted.

The result does not prove (7). Establishing it for every even endpoint, together with \(A_u\ge0\) for every odd \(u\), would prove the full sign condition through the existing transfer. The remaining core comparison is explicit.

## 4. The constant two is optimal for this universal linear budget

The factor two in (2) cannot be replaced by a smaller universal constant if one seeks a bound valid for arbitrary nonnegative inputs in place of the numbers \(W_N^-\), using the same actual prime incidences and dyadic weights.

Let \(p\) range over odd primes, and take

\[
n=2(p-1),\qquad N=p-1,\qquad
u=\operatorname{oddpart}(n),\qquad j=v_2(n).
\]

Then \(N=n/2\), so every lower level has \(n_k<2N\) and cannot contribute this marked degree. At the endpoint, the associated prime is precisely \(p=n-N+1\). Thus

\[
c_{n,u}(N)=\frac1{p(p+1)}.
\]

If a universal bound \(c_{n,u}(N)\le C/(nN)\) held, it would force

\[
C\ge\frac{nN}{p(p+1)}
=\frac{2(p-1)^2}{p(p+1)}
\longrightarrow2.
\tag{8}
\]

There are arbitrarily large odd primes, so \(C<2\) is impossible. Equivalently, test the linear inequality on a nonnegative input supported only at this one \(N\).

This optimality statement concerns the universal budget operator. It does not assert that any actual \(W_{p-1}\) is negative, or that the catalogue sequence realizes the concentrated test inputs.

## 5. Evidence and source scope

This proof uses only the already-frozen compensation identity, finite summation, and an exact finite geometric series. No additional coefficient computation, range scan, external source, remote mutation, or Lean execution is involved. The existing six edge fixtures of the parent packet remain unchanged.

The manifest binds this addendum to [ACTUAL_CUTOFF_COMPENSATION.md](../ACTUAL_CUTOFF_COMPENSATION.md) and its exact source hash. Any independent review is kept separately.
