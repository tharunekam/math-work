# Recovery on prescribed products of prime coordinates

Let \(Q\) be a set of distinct positive integers with one residue \(a_q\) for each modulus. Write \(G=\prod_p\mathbb Z_p\), let \(\mu\) be Haar probability, and put
\[
 U=\bigcup_{q\in Q}[a_q]_q,\qquad \beta=\mu(U),\qquad
 B_z=\{n\ge1:\ \exists q\in Q,\ q\le n,\ n\equiv a_q+z\bmod q\}.
\]
Write \(C_t(z)=|B_z\cap[1,t]|\), \(W_t(z)=\sum_{n\le t,\ n\in B_z}1/n\), and \(H_t=\sum_{n\le t}1/n\). Endpoints in these sums are integers, with flooring for a real argument. All primes below are ordinary rational primes. The recovery laws concern a single fixed residue system.

## Product coupling

Let \(\nu=\bigotimes_p\nu_p\), where \(\nu_p\) is any Borel probability on \(\mathbb Z_p\). Let \(\delta_p\) be the total variation distance between the first-digit law of \(\nu_p\) and the uniform law on \(\mathbb F_p\). At each \(N\) choose a finite set of primes \(I_N\), positive exponents \(e_p\) for \(p\in I_N\), and \(M_N=\prod_{p\in I_N}p^{e_p}\). Suppose that as \(N\to\infty\)
\[
 M_N=o(N),\qquad
 H_N\left(\sum_{p\in I_N}p^{-e_p-1}
       +\sum_{\substack{p\le N\\p\notin I_N}}
          (p^{-2}+\delta_p/p)\right)=o(1).                    \tag{1}
\]
Then \(C_N/N\to\beta\) and \(W_N/H_N\to\beta\) in \(L^1(\nu)\).

Here is a proof with explicit finite errors. Draw \(z\) from Haar probability and independently sample \(w_p\sim\nu_p\) at \(p\in I_N\). Choose the unique \(0\le b<M_N\) with \(z_p-b\equiv w_p\pmod{p^{e_p}}\) for these primes. Conditional on the coordinates used so far, \(z_p-b\) at the other primes are independent and Haar. Couple its first digit maximally with a digit having the first-digit law of \(\nu_p\), so the probability of a discrepancy equals \(\delta_p\). Given the output digit, sample the rest of \(w_p\) with the corresponding conditional law of \(\nu_p\), independently across primes. This produces exactly \(\nu\). Finite-dimensional distributions suffice for this construction.

Define a modulus to be changed when the centers \(z-b\) and \(w\) disagree modulo \(q\). Such a modulus is a multiple of some \(p^{e_p+1}\) for \(p\in I_N\), or of some \(p^2\) for \(p\notin I_N\), or of an unmatched first digit's prime \(p\notin I_N\). A delayed residue modulo \(q\), represented by \(a\in[0,q)\), can occur only at \(a+kq\) for integers \(k\ge1\). Its count up to \(N\) is at most \(N/q\), and its harmonic sum is at most \(H_N/q\). In particular the directional difference between the counts for the two centers, normalized by \(N\), is at most the sum of \(1/q\) over changed \(q\le N\). The same is true of the harmonic counts normalized by \(H_N\). Use once the elementary inequality
\[
 \sum_{\substack{q\le N\\d\mid q}}1/q=H_{\lfloor N/d\rfloor}/d\le H_N/d .
\]
The expectation of the directional difference is bounded above by the second expression in (1).

Every \(n\in B_{z-b}\) gives \(n+b\in B_z\), since activation is preserved by moving forward. Thus \(C_N(z-b)\le C_N(z)+b\). Also \(\mathbb E_\mu C_N/N\le\beta\), because for each \(n\) the event of a hit is a Haar translate/reflection of the union of the cylinders for \(q\le n\), with measure at most \(\beta\). These facts yield \(\limsup\mathbb E_\nu C_N/N\le\beta\). For every finite \(F\subseteq Q\) its union is periodic beyond \(\max F\) and has fixed density \(\mu(\bigcup_{q\in F}[a_q]_q)\), uniformly in \(z\) since the head has only finitely many translations. Finite unions approach \(\beta\) from below. Hence \(\inf_z C_N(z)/N\ge\beta-o(1)\), giving the claimed \(L^1\) convergence. Summation by parts gives the harmonic assertion under the same ordinary-shift budget \(M_N=o(N)\): \(W_N=C_N/N+\sum_{n<N}C_n/[n(n+1)]\), with positive weights of total \(H_N\) when applied to \(C_n/n\). Alternatively the published signed harmonic shift bound gives a direct proof when \(\log(1+M_N)=o(\log N)\).

Any \(\nu\)-positive measurable conditioning event, including any such cylinder, preserves the result by dividing the unconditional \(L^1\) bound by that event's probability. More generally it persists under any probability absolutely continuous with respect to \(\nu\), by truncating its Radon–Nikodym derivative and using the boundedness of the averages. One may prescribe arbitrary fixed full coordinates at any finite set of primes, even on a \(\nu\)-null fiber, by replacing their marginals with point masses and including those primes in \(I_N\) with adequate exponents. The latter assertion requires (1) for the modified set of parameters. All applications below admit this finite modification.

## Prescribed sections and sparse pinned primes

For each prime outside a set \(S\), take a nonempty \(A_p\subseteq\mathbb F_p\) with \(r_p=p-|A_p|=o(\log p)\) as \(p\to\infty\) outside \(S\). The first-digit law may be uniform on \(A_p\), with any conditional measure above each digit, so \(\delta_p=r_p/p\). This includes a fixed lift \(s_p(a)\in\mathbb Z_p\) for each \(a\in A_p\). On \(S\) take arbitrary marginals, including any prescribed points. Assume
\[
 \pi_S(t)=o\big(\sqrt{t/\log t}\big).
\]
Put \(h=\log N,\ T=h^3,\ P=h^2/\log h\). Choose \(g\to\infty\) sufficiently slowly that \(y=h/g\ge\sqrt h\) and \(g\sup_{p>\sqrt h,\ p\notin S}(1+r_p)/\log p=o(1)\). For all \(p\le y\) prescribe \(e_p=\lfloor\log T/\log p\rfloor\); for \(p\in S\) with \(y<p\le P\) prescribe \(e_p=1\). The log-period is at most \(\pi(y)\log T+\pi_S(P)\log P=o(h)\). The small-prime higher-power error is \(O(h\pi(y)/T)=o(1)\). All squared-prime errors with \(p>y\) total \(O(h/(y\log y))=o(1)\) by the choice of \(g\) (one can also impose \(g\le\sqrt{\log h}\)). The error from the allowed first digits outside \(S\) is at most
\[
 O\left(\frac{h}{y}
 \sup_{\substack{p>y\\p\notin S}}\frac{r_p}{\log p}\right)=o(1),
\]
using \(\sum_{p>y}\log p/p^2\ll 1/y\). For \(p\in S,\ p>P\), charge the whole prime. Partial summation gives
\(\sum_{p\in S,\ p>P}1/p=o(1/\sqrt{P\log P})=o(1/h)\). For instance, the contribution of the dyadic interval \((2^jP,2^{j+1}P]\) is bounded by a common little-oh factor times \(2^{-j/2}/\sqrt{P\log P}\). This proves (1) and the two recovery laws. The growth condition is sufficient.

## Maximal estimates and almost-sure content

The two conclusions imply
\[
 \mathbb E_\nu\frac1N\max_{1\le t\le N}|C_t-\beta t|\ \longrightarrow0,
 \qquad
 \mathbb E_\nu\frac1{H_N}\max_{1\le t\le N}|W_t-\beta H_t|\
 \longrightarrow0 .                                           \tag{2}
\]
Fix an integer \(k\ge2\). For the ordinary estimate divide \([0,N]\) into \(k\) intervals of lengths at most \(N/k+1\). For the harmonic estimate use the first index at which \(H_t\ge jH_N/k\) for \(1\le j\le k\), with \(t_0=0\); round-off in \(H_t\) is at most 1. At each positive grid point the endpoint tends to infinity and its expected absolute deviation, normalized by the final \(N\) or \(H_N\), tends to zero by the pointwise-in-scale \(L^1\) law. Between grid points monotonicity traps the deviation between the endpoint deviations up to the increment of \(\beta t\) or \(\beta H_t\). Sum the finitely many grid errors and then send \(k\to\infty\).

Consequently the supremum of the ordinary relative error on \([aN,N]\), or of the harmonic relative error on \([N^a,N]\), tends to zero in \(L^1\) for fixed \(0<a<1\). Take a deterministic subsequence along which the expectations in (2) are summable. Both normalized maxima tend to zero almost surely on it, and both ordinary and logarithmic lower densities equal \(\beta\) almost surely by the uniform lower bound. Neither a full-sequence almost-sure density conclusion nor an all-future-endpoints maximal estimate is obtained from (2).

## Optional stronger recovery for nearly uniform first digits

The following argument exploits one witness per actual hit. For a first-digit law \(\pi_p\), set
\[
 \gamma_p=\max_{a:\pi_p(a)>0}
 \left(1-\min\left(1,\frac{1}{p\pi_p(a)}\right)\right).
\]
If \(w_p\sim\nu_p\) is sampled first, one can couple a Haar first digit \(t_p\) with the first digit of \(w_p\) so that the conditional mismatch probability given \(w_p\) is at most \(\gamma_p\). Indeed the common mass on the diagonal at \(a\) can be set equal to \(\min(\pi_p(a),1/p)\); transport the leftover masses off the diagonal. For a uniform allowed set \(\gamma_p=r_p/p\).

Outside the same sparse exceptional set \(S\) suppose instead that
\[
 \gamma_p=o\!\left(\frac{\log\log p}{\log p}\right).
                                                                    \tag{3}
\]
Then both recovery laws and (2) still hold. Set \(y=h/\sqrt{\log h}\) and keep the matching exponents, \(P\), and exceptional-prime treatment of the previous section. The small-prime powers, all \(p^2\) with \(p>y\), and all \(p\in S\) above \(P\) together cost \(o(1)\) by the same calculations. It remains to bound first-digit changes at \(p>y\) outside \(S\). Fix \(\eta>0\) and put \(f(q)=\sum_{p\mid q,\ p>y,\ p\notin S}\gamma_p\). We first establish
\[
 \sum_{\substack{q\le N\\ f(q)>\eta}}1/q=o(1).                    \tag{4}
\]
For \(\lambda=3\log h/\eta\), the Euler product gives
\[
 \sum_{q\le N}\frac{e^{\lambda f(q)}}q
 \le O(h)\exp\!\left(\sum_{y<p\le N,\ p\notin S}
                 \frac{e^{\lambda\gamma_p}-1}{p}\right).
\]
The exponent is \(o(\log h)\). To see this, for \(p>y\) let \(k_y=\sup_{p>y,\ p\notin S}\gamma_p\log p/\log\log p\to0\). Then \(\max_{p>y}\lambda\gamma_p=o(\log\log y)\) and \(\sum_{p>y,\ p\notin S}\gamma_p/p\ll k_y\log\log y/\log y\), by dyadic summation with the prime number upper bound. Since \(e^u-1\le ue^u\) and \(\log y\sim\log h\), the exponent is at most \((\log y)^{o(1)}O_\eta(\log\log y)=o(\log h)\). Multiplying by \(e^{-\lambda\eta}=h^{-3}\) proves (4).

For this proof sample the whole \(w\sim\nu\) first, and independently sample Haar \(z_p\) at the matched primes. Construct the same negative shift \(b\) by CRT. At every other \(p\), use the reverse coupling just described, then draw an independent Haar lift of \(t_p\) and **add** \(b\) to obtain \(z_p\). After integrating over the unconditioned high digits of \(w\), these high coordinates are independent Haar conditional on everything used in the CRT, so \(z\) is Haar. Conditional on the whole \(w\), the probability of a mismatch at each such \(p\) is bounded by \(\gamma_p\), regardless of \(b\).

For each physical \(n\le N\) hit by \(B_w\), assign one activated witness \(q=q(n,w)\), for instance the smallest. The normalized contribution of witnesses with \(f(q)>\eta\) is at most (4), uniformly in \(w\), for both types of average. Witnesses divisible by the large powers or sparse primes already charged cost \(o(1)\). For every remaining witness, the conditional probability, given \(w\), that its first digits fail to match is at most \(f(q)\le\eta\). Its physical contribution is therefore lost with conditional probability at most \(\eta\). The expected normalized count of all such lost hits is at most \(\eta\), since each physical integer was assigned once. Thus the expected directional discrepancy is at most \(\eta+o_\eta(1)\); send \(\eta\downarrow0\). The shift and lower-envelope steps of the product coupling now apply. In particular the product-section recovery conclusion permits \(r_p=o(p\log\log p/\log p)\) outside \(S\). Higher digits remain arbitrary.

## Source and scope

The ambient result on Haar and category, and the signed harmonic shift estimate, appear in [Translation dynamics](https://erdosproblems.ai/wiki/research/erdos_25/translation_dynamics). The prime estimates used here are the classical Chebyshev upper bound and Mertens' product bound. The claims above recover the lower density and convergence in probability for specified, possibly singular, products. They give no resolution of the full logarithmic-density problem at every center.
