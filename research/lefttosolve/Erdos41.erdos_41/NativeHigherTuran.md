# Higher-order native difference sets and their complementary Turán constants

Let \(A\subset\mathbb Z\) be an ordinary \(B_h\) set, so the multiset of any \(h\) summands is determined by their sum, repetitions allowed. Write \(sA\) for the sums of exactly \(s\) elements. For a symmetric finite integer set \(S\ni0\), define
\[
\mathcal T(S)=\sup \{P(0)/\widehat P(0):\,0\ne P\ge0,\ {\rm supp}\,\widehat P\subset S\}.
\]
The admissible polynomials are real trigonometric polynomials. The constructed witnesses also have nonnegative Fourier coefficients. Fix \(1\le s<h/2,\ k=h-s\), a positive integer \(H\), and write
\[
S_H=(sA-sA)\cap[-H,H],\qquad S'_H=\{0\}\cup([-H,H]\setminus S_H).
\]
If \(A\) contains \(n\ge1\) sites in some interval of width at most \(H/k\), then, with positive constants depending only on \(h,s\),
\[
 {n+s-1\choose s}\le\mathcal T(S_H)\le C_{h,s}(2H+1)n^{-k},\qquad
 c_{h,s}n^k\le\mathcal T(S'_H)\le(2H+1)/{n+s-1\choose s}. \tag{1}
\]
In particular, a positive increasing \(B_h\) row satisfying \(a_j\le D j^h\) forces simultaneous matching orders \(H^{s/h}\) and \(H^{1-s/h}\), for all sufficiently large \(H\). No confinement of the other sites of \(A\) is required. The bounds include the full ambient differences, even those represented by two \(s\)-sums whose summands lie outside the chosen interval.

## A positive polynomial on the complement

Take \(F\) to be the chosen \(n\)-site subset and put \(z_x=e^{2\pi i x\theta}\). Define \(M_k(\theta)\) as the sum of
\[
 z_{x_1}\cdots z_{x_k}\overline{z_{y_1}\cdots z_{y_k}}
\]
over **ordered** \(2k\)-tuples of pairwise different sites of \(F\). All Fourier coefficients are nonnegative. Its spectrum lies in \([-H,H]\), since the common translation of the \(k\) positive and \(k\) negative sites cancels. In fact the whole spectrum misses \(sA-sA\). If \(\sum x_i-\sum y_i=\sum u_j-\sum v_j\) with \(u,v\) from \(A^s\), the \(B_h\) property at \(k+s=h\) identifies the multisets \(x\sqcup v=y\sqcup u\). Each of the \(k\) distinct \(x_i\) is absent from the \(y\)-list, so all would have to occur among the \(s<k\) terms of \(u\). This also excludes frequency zero.

For any \(n\) complex phases on the circle, put \(p=\sum_x z_x\). Write \(L=(2k)!\). The following uniform bound controls the negative part:
\[
 |M_k-|p|^{2k}|\le L n\max(|p|,\sqrt n)^{2k-2}. \tag{2}
\]
Indeed, inclusion-exclusion on set partitions of the ordered \(2k\) slots has identity-partition term \(|p|^{2k}\). A block of size \(b\ge2\) contributes a signed power sum of absolute value at most \(n\). Every singleton contributes \(p\) or \(\bar p\). If there are \(r\) singletons, at most \((2k-r)/2\) other blocks remain, and \(2k-r\ge2\) in every other partition. Thus the absolute value without its Möbius coefficient is at most \(n\max(|p|,\sqrt n)^{2k-2}\). The sum of absolute Möbius coefficients is \((2k)!\), by regarding each block as a permutation cycle. Symmetry under exchanging the two lists makes \(M_k\) real.

When \(|p|^2\ge L n\), (2) gives \(M_k\ge0\). Otherwise it gives \(M_k\ge-L^k n^k\). Therefore
\[
 K(\theta)=M_k(\theta)+L^k n^k
\]
is nonnegative, supported in \(S'_H\) in frequency, of mean \(L^k n^k\), and \(K(0)=(n)_{2k}+L^kn^k\); here \((n)_{2k}=0\) for \(n<2k\). For \(n\ge4k\), \((n)_{2k}\ge(n/2)^{2k}\); for \(n<4k\), the constant polynomial suffices. This proves the lower complementary estimate.

For the other lower bound take \(E=sF\), whose \({n+s-1\choose s}\) sums are distinct. Its diameter is at most \(sH/k\le H\). The polynomial \(|\sum_{u\in E}e(u\theta)|^2\) has support in \(S_H\) and peak-to-mean ratio \(|E|\).

For any admissible polynomials \(P,P'\) on these two complementary integer spectra, their product has integral \(\widehat P(0)\widehat {P'}(0)\) by Fourier orthogonality. Its degree is at most \(2H\); averaging over the \(2H+1\) equally spaced angles computes this integral exactly. The summand at zero gives \(\mathcal T(S_H)\mathcal T(S'_H)\le2H+1\), proving both upper estimates. This elementary sampled argument suffices for these interval-truncated constants. Finite-group standard-complement linear-programming duality is treated by [Matolcsi and Ruzsa, Theorem 4.2](https://arxiv.org/pdf/1207.1781#page=6).

## The endpoint is different even for the entire ambient difference set

For every finite \(B_{2s}\) seed there is an infinite \(B_{2s}\) extension in the integers whose \(sA-sA\) is all of \(\mathbb Z\). The extension can be positive when the seed is positive. Thus at \(h=2s\) even the lower complementary estimate in (1), considered for arbitrary rows and arbitrarily large local populations, fails. This example concerns unconstrained growth.

Given a finite nonempty \(B_{2s}\) set \(F\) and a positive missing \(d\notin sF-sF\), write \(\alpha_i=1\) for \(1\le i\le s\) and \(\alpha_i=-1\) for \(s<i\le2s\). For a sufficiently large positive integer \(T\), take
\[
 b_i=T^{2s}+T^i\quad(1\le i<2s),\qquad
 b_{2s}=T^{2s}+\sum_{i<2s}\alpha_i T^i-d.
\]
These positive sites are distinct, can be placed past any prescribed bound, and satisfy \(\sum_i\alpha_i b_i=d\). Consider any possible collision between two multisets of size \(2s\) from \(F\cup\{b_i\}\). Let \(e_i\) be the differences of their new-site counts. A polynomial identity in \(T\) forces \(e_i=-\alpha_i e_{2s}\) by its distinct positive powers \(T^i\); the coefficient of \(T^{2s}\) then also vanishes. Thus \(e=t\alpha,\ |t|\le2\). For \(t=0\), the new portion cancels, and \(B_{2s}\) identifies the old portion after padding with an old site if needed. For \(|t|=1\), after common terms are cancelled there can be at most \(s\) old terms on each side and their counts are equal, so \(\pm d\) would lie in \(sF-sF\) by padding. For \(|t|=2\) the new coefficients use all \(2s\) terms on both sides and \(2d\ne0\). The only identities are consequently trivial, and choosing \(T\) beyond the finitely many roots of all other candidate polynomials protects \(B_{2s}\). An empty seed can first receive a singleton. Enumerate the positive integers, performing the extension whenever the next difference is absent. If only finitely many extensions were needed the resulting finite difference set would be all the integers, so the union is infinite.

The primitive-frequency polynomial and its complement bound are mathematical proofs. The companion script directly enumerates spectra, phase evaluations and small endpoint grafts. It uses ordinary integer sums and exact Gaussian-integer arithmetic. The signed-spectrum exclusion, including arbitrary repeated summands on either side within the two proper roles, is kernel-proved in `NativeHigherTuran.avoids`. The partition bound and the analytic Turán inequalities in (1) have the proof above.
