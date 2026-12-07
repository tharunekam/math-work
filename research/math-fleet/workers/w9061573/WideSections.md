# Broad digit sections for extremal singleton translations

Let \(D\) be a set of distinct positive integers, with one class \(a_q\bmod q\) for each \(q\in D\). Put \(G=\prod_p\mathbb Z_p\), let \(\beta\) be the Haar measure of the union of the full classes, and define
\[
B_z=\{n\ge1:\exists q\in D,\ q\le n,\ n\equiv a_q+z\pmod q\},
\qquad F_N(z)=H_N^{-1}\sum_{n\le N,\ n\in B_z}1/n .
\]
Here \(H_N=\sum_{n\le N}1/n\), \(M_N=\max_G F_N\), \(m_N=\min_G F_N\), and \(\Lambda=\limsup M_N\). For each prime choose a nonempty \(A_p\subseteq\mathbb F_p\) and a section \(s_p:A_p\to\mathbb Z_p\) of reduction modulo \(p\). Write \(r_p=p-|A_p|\), \(\delta_p=r_p/p\), and \(K=\prod_p s_p(A_p)\). Let \(\nu\) be the product of the uniform distributions on the finite sets \(s_p(A_p)\).

**Theorem.** For every nonempty relatively open subset \(O\subseteq K\) the following statements hold.

1. If \(\log(1+r_p)=o(\log p)\), then \(M_N-\sup_O F_N\to0\) and \(\inf_O F_N-m_N\to0\). On a comeager subset of \(K\) the lower and upper limits are respectively \(\beta,\Lambda\).
2. More generally, if \(\limsup_p \log(1+r_p)/\log p\le\theta<1\), then
\[
\limsup_N \sup_O F_N\ \ge\ \beta+(1-\theta)(\Lambda-\beta),
\qquad
\inf_O F_N-m_N\longrightarrow0 .
\tag{1}
\]
Thus a strict excess \(\Lambda>\beta\) gives oscillation on a comeager subset of \(K\) with at least the indicated upper limit.
3. For lower-envelope recovery alone it suffices that \(\delta_p=o(\log\log p/\log p)\). Under this hypothesis \(F_N\to\beta\) in \(L^1(\nu)\), also conditional on any fixed nonempty basic cylinder in \(K\). In particular \(\inf_O F_N-m_N\to0\).

All limits in \(p\) are through the primes. The two larger hypotheses in parts 2 and 3 serve different purposes. The product-law conclusion in part 3 is convergence in probability and in \(L^1\). It does not assert pointwise convergence for all \(N\) at almost every point of the section.

## Witness weights and the cutoff

Fix a nonempty basic cylinder inside \(O\), prescribing exact values at finitely many primes. Write \(H=\log N\), \(y=H/\sqrt{\log H}\), \(T=H^3\), \(e_p=\lfloor\log T/\log p\rfloor\) for \(p\le y\), and \(L=\prod_{p\le y}p^{e_p}\). The elementary prime bounds yield \(\log L\le\pi(y)\log T=o(H)\). The finitely prescribed primes are all \(\le y\) for sufficiently large \(N\).

For any fixed translate, assign each hit \(n\) one witnessing modulus. The normalized harmonic mass assigned to \(q\) is at most \(1/q\), since its active members have form \(a+kq\) with \(k\ge1\) and \(0\le a<q\). Distinctness bounds the mass of assigned witnesses divisible by any \(d\) by \(H_N/d\). Hence the witnesses divisible by any \(p^{e_p+1}\), \(p\le y\), or by any \(p^2\), \(p>y\), have total mass at most
\[
H_N\left(\frac{\pi(y)}T+\sum_{p>y}\frac1{p^2}\right)=o(1).
\tag{2}
\]
Here \(\sum_{p>y}1/p^2\ll1/(y\log y)\) by Chebyshev and partial summation. For a retained witness, matching the prescribed powers at small primes and first digits at its remaining prime factors preserves its entire class.

## Peaks

Fix a source translate \(z\) and assign witnesses at this source. At every \(p\le y\) choose \(w_p\in s_p(A_p)\), retaining the prescribed cylinder values. Choose \(0\le b_0<L\) with \(z+b_0\equiv w_p\bmod p^{e_p}\) there. Use
\[
J=\left\lceil H^3(1+\max_{p\le N}r_p)\right\rceil,\qquad b_j=b_0+jL,\quad 1\le j\le J.
\]
At \(p>y\), if the first digit of \(z+b_j\) is allowed, use the unique section lift of this digit in \(w^{(j)}\). Otherwise choose any allowed lift. These completed points belong to the cylinder.

For a fixed large prime \(p\), the fraction of indices \(j\) with a forbidden digit is at most \(\delta_p+r_p/J\), since \(p\nmid L\). Under part 2 choose a fixed \(c>0\) with \(r_p/p\le p^{-c}\) eventually. Discard witnesses with \(\omega(q)>R=\lceil5\log H\rceil\), where \(\omega\) counts distinct prime factors. Their total assigned mass is
\[
\le 2^{-R}\sum_{q\le N}2^{\omega(q)}/q\le 2^{-R}H_N^2=o(1).
\]
The middle bound follows from \(2^{\omega(q)}\le\tau(q)\) and the divisor sum. For each remaining witness outside (2), the fraction of indices that lose its class is at most \(R(y^{-c}+H^{-3})=o(1)\). The witness was chosen before \(j\), so averaging and then summing the assigned weights is valid. There is some \(j\) for which the total normalized mass of source hits lost from these coordinate mismatches is \(o(1)\). The estimates are uniform in \(z\), and also apply if only a subset of its hits is assigned.

In part 1, \(\log(1+\max_j b_j)=o(H)\). A preserved source hit gives a destination hit at \(n+b_j\): its witness remains active and the congruence matches. Shifting the harmonic weights of any subset of \([1,N]\) forward by \(b_j\), including the cutoff at \(N\), costs at most \(H_{\min(b_j,N)}\) before normalization. Thus \(\sup_O F_N\ge M_N-o(1)\) on choosing \(z\) maximal.

For part 2, \(\log(1+\max_j b_j)\le(\theta+o(1))H\) and \(b_j\le N/2\) eventually. Fix a finite initial head through \(Q\), of full measure \(\beta_Q\); write \(V_{z,Q}\) for its full translated union on the integers. Its harmonic sum through \(X\) is \(\beta_Q H_X+O_Q(1)\), uniformly in the translate. The full and delayed head differ only at \(n<Q\). Assign only source hits outside \(V_{z,Q}\). For all sufficiently large \(N\), \(w^{(j)}\) agrees with \(z+b_j\) on the entire head. Thus a preserved shifted witness outside the head remains outside the destination head, and the latter adds back \(\beta_Q H_N+O_Q(1)\).

For any fixed \(\xi>0\), the mass lost from source points \(n\le b_j\) outside the head is at most
\[
(\Lambda+\xi-\beta_Q)H_{b_j}+O_{Q,\xi}(1).
\]
Indeed \(F_X(z)\le\Lambda+\xi\) at every \(z\) and all sufficiently large \(X\), while the delayed head contributes at least \(\beta_Q H_X-O_Q(1)\). For \(n>b_j\) the remaining loss of harmonic weights is at most \(b_j\sum_{n>b_j}n^{-2}+O(1)=O(1)\); the cutoff tail costs at most \(H_N-H_{N-b_j}=O(1)\). Coordinate mismatches cost \(o(H_N)\) for the chosen \(j\). Consequently along a maximizing subsequence the destination lower bound is \(\Lambda-\theta(\Lambda+\xi-\beta_Q)\). Exhausting the head and taking \(\xi\downarrow0\) proves the first assertion of (1).

## Troughs and a reverse coupling

We give the uniform-section case of the product-law argument. This proof is also valid for the larger digit defects of part 3. For any fixed \(\eta>0\), define
\[
f(q)=\sum_{p\mid q,\ p>y}\delta_p .
\]
Then
\[
\sum_{\substack{q\le N\\ f(q)>\eta}}1/q=o_\eta(1).
\tag{3}
\]
For details, put \(A=3/\eta,\ \lambda=A\log H\). For large \(N\), the hypothesis implies \(\delta_p\le\gamma\log\log p/\log p\) for all \(p>y\), with fixed \(A\gamma<1/8\). Since \(\log y\sim\log H\), \(e^{\lambda\delta_p}\le(\log y)^{1/3}\) uniformly. Partial summation gives \(\sum_{p>y}\delta_p/p\ll\gamma\log\log y/\log y\). The elementary Euler product \(\prod_{p\le N}(1-1/p)^{-1}\ll\log N\) therefore gives
\[
\sum_{q\le N}\frac{e^{\lambda f(q)}}q
 \ll H\exp\left(\sum_{y<p\le N}\frac{e^{\lambda\delta_p}-1}{p}\right)
 =H^{1+o_\eta(1)} .
\]
Indeed the exponent is \(O_\eta((\log y)^{1/3}\log\log y)=o(\log H)\). Multiplication by \(e^{-\lambda\eta}=H^{-3}\) proves (3).

Sample \(Z\) with Haar law. At \(p\le y\) independently sample section values \(W_p\) from their uniform laws except at the finitely prescribed primes, where their values are fixed. Choose \(0\le b<L\) by CRT so \(Z-b\) agrees with \(W_p\) to exponent \(e_p\) there. The shift depends only on the small coordinates and independent small-coordinate choices. Consequently the first digits \(t_p=(Z_p-b)\bmod p\) at \(p>y\) are independent uniform digits, also independent of the small data. If \(t_p\in A_p\), take \(W_p=s_p(t_p)\). Otherwise resample an independent uniform digit of \(A_p\) and apply \(s_p\). The law of \(W\) is exactly \(\nu\) conditioned on the prescribed cylinder.

Conditional on the whole section point \(W\), the probability that \(t_p\) disagrees with \(W_p\bmod p\) is \(\delta_p\) for each \(p>y\). Indeed for any \(a\in A_p\), \(\Pr(t_p\notin A_p,\ W_p=s_p(a))=\delta_p/|A_p|\) and \(\Pr(W_p=s_p(a))=1/|A_p|\); the other coordinates do not affect this identity. Select witnesses as functions of \(W,n\). For a witness outside (2) and (3), the conditional probability of losing its class in \(Z-b\) is at most \(f(q)\le\eta\). The discarded witness mass is \(o_\eta(1)\), uniformly in \(W\). Thus
\[
\mathbb EF_N(W)\le\mathbb EF_N(Z-b)+\eta+o_\eta(1)
\le \mathbb EF_N(Z)+H_L/H_N+\eta+o_\eta(1)
\le \beta+\eta+o_\eta(1).
\]
The middle inequality follows pointwise from forward translation of the delayed union at \(Z-b\), including for this random \(b\). The last inequality follows by Haar averaging the full prefix through each \(n\). We are bounding excess from \(W\) to \(Z-b\), so it is essential that the witnesses in this step were chosen at \(W\).

Finite periodic heads give \(F_N(w)\ge\beta-o(1)\) uniformly on \(G\), by first fixing and then exhausting the head. Letting \(\eta\downarrow0\) yields the asserted conditional \(L^1\) convergence. In particular \(\inf_O F_N\to\beta\) for every fixed \(O\). The uniform lower bound and Haar expectation also give \(m_N\to\beta\).

For the category conclusions, combine the peak subsequences with recovery on every fixed relative cylinder. At any positive slack below the applicable upper bound and above \(\beta\), the corresponding unions of peak and trough events over arbitrarily late \(N\) are open and dense in \(K\). Baire's theorem and a countable intersection give the claims.

The published translation theorem establishes the full-group extrema and the favorable shift inequalities. The first-hit pruning and the conditional digit coupling here extend those conclusions to prescribed Haar-null sections. The existence of a strict excess for any singleton system remains open. [Translation dynamics](https://erdosproblems.ai/wiki/research/erdos_25/translation_dynamics)

## Exact ordinary-count extrema with larger excluded digit sets

Write \(G_N(z)=|B_z\cap[1,N]|/N\), \(M_N^{\rm nat}=\max_G G_N\), \(m_N^{\rm nat}=\min_G G_N\) and \(\Lambda_{\rm nat}=\limsup_N M_N^{\rm nat}\). The ordinary upper envelope \(\Lambda_{\rm nat}\) is a separate quantity from the logarithmic upper envelope \(\Lambda\).

**Corollary.** Suppose
\[
\frac{\log(p/(1+r_p))\log\log p}{\log p}\longrightarrow+\infty .
\tag{4}
\]
For every nonempty relatively open \(O\subseteq K\),
\[
M_N^{\rm nat}-\sup_O G_N\longrightarrow0,\qquad
\inf_O G_N-m_N^{\rm nat}\longrightarrow0.
\]
A comeager subset of \(K\) has lower and upper ordinary densities \(\beta,\Lambda_{\rm nat}\). This applies in particular whenever \(\limsup \log(1+r_p)/\log p<1\), and also to some choices whose exponent tends to one.

**Proof.** Set \(H=\log N,\ R_N=\max_{p\le N}(1+r_p),\ D_N=\log(N/R_N)\), and \(s=D_N\log H/H\). Then \(s\to\infty\). For \(p\le\sqrt N\) one has \(1+r_p\le p\le\sqrt N\). For \(\sqrt N<p\le N\), the infimum of the left side of (4) over this range tends to infinity, and \((\log p)/\log\log p\gg H/\log H\) uniformly. Taking the minimum of these two bounds for \(\log(N/(1+r_p))\) proves the assertion.

Use \(y=(H/\log H)\sqrt{s}\), \(T=H^3\), and the same \(e_p,L\) as above. Since \(s\le\log H\), \(\log y\sim\log H\); also \(y/D_N=1/\sqrt{s}\). Thus \(\log L=O(y)=o(D_N)\) and \(H/(y\log y)=O(1/\sqrt{s})\). The ordinary normalized count of one active residue is at most \(1/q\), including when its first hit is at \(q\). Consequently the witnesses discarded in (2) again cost \(o(1)\), as do the witnesses with \(\omega(q)>5\log H+1\) by the same reciprocal divisor sum.

Repeat the source assignment and positive CRT shift with \(J=\lceil H^3R_N\rceil\). Condition (4) implies \(r_p/p\le(\log p)^{-3}\) eventually. Uniformly for the retained witnesses, the fraction of bad indices is at most
\[
(5\log H+1)\big((\log y)^{-3}+H^{-3}\big)=o(1).
\]
Every candidate shift now satisfies
\[
\frac{b_j}{N}\le\frac{(J+1)L}{N}
\le\exp\{-D_N+O(\log H)+o(D_N)\}=o(1).
\]
Here \(D_N\gg H/\log H\). Forward physical translation costs at most \(b_j/N\) in ordinary count. An index with negligible witness loss therefore proves the required approximation to \(M_N^{\rm nat}\), without a finite-head correction.

For the lower envelope the reverse coupling above also works for ordinary counts. The cost of one assigned class is at most \(1/q\); (2), (3), and the conditional mismatch probabilities therefore apply without change under the hypothesis \(\delta_p=o(\log\log p/\log p)\), which follows from (4). In that coupling use its original \(y=H/\sqrt{\log H}\), so the negative shift has \(b<L=N^{o(1)}\), of cost \(b/N=o(1)\). Haar averaging gives \(\mathbb E G_N(Z)\le\beta\), and the finite full heads give \(G_N(w)\ge\beta-o(1)\) uniformly in \(w\). It follows that \(m_N^{\rm nat}\to\beta\), and \(G_N\to\beta\) in \(L^1\) under the product section law conditional on every fixed basic cylinder. This proves the lower-envelope assertion. Applying the same Baire argument to the ordinary-count peaks and troughs gives the category conclusion.

