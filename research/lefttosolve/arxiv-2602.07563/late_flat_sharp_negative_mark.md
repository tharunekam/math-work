# A two-sided power law for genuine terminal-mark zeros at fixed terminal surplus

Fix an integer \(g\ge1\) and \(a=-A\) with \(0<A<1\). Orient the true queue with \(m=k+g\), arbitrary other dimension \(n\ge k\), and spectral price \(z=an\). For the normalized physically tilted survivor polynomial \(P_k(y)=\mathbb E_{an}(1+y)^{Q_k}\), its nearest complex zero satisfies
\[
           c_{A,g}\,k^{-\beta}\le \min\{|y|:P_k(y)=0\}
                    \le C_{A,g}\,k^{-\beta},\qquad
              \lambda=(1+A)^{-1},\quad \beta=1-\lambda.
\]
The bounds are uniform in \(n\) at large ranks and locally uniform in \(A\). They include an exactly fixed normalized Wästlund argument \(u=-A\) by replacing \(a\) by \((m/k)u\): the change in the exponent times \(\log k\) tends to zero. These are zeros of the auxiliary survivor mark. The proof also gives actual nonperturbative exponential tails for the negative real cutoff at fixed \(g\).

## A uniform all-orders Mellin estimate

In the notation \(F_s=F_{k,k+s,n}(-An)\), put \(D_{s,k}=\prod_{i=1}^k(i+s)/(i+\lambda s)\). For all integers \(r\ge1\), at fixed \(g\),
\[
                F_{g+r}/F_g\le e^{C_{A,g} r}\,D_{g+r,k}/D_{g,k}. \tag{1}
\]
The transposed path comparison from `late_flat_negative_surplus_residue.md` and the incremental proof in `late_flat_negative_spectral_widening.md` give the exact per-hold ratio \(R(b)=[1+r/(i+g)]/[1+r/(i+g+A i b)]\), increasing in \(0\le b\le1\). Its maximum is \(D\)'s single-stage ratio. The first positive hold at each stage therefore costs at most that deterministic ratio. Every further positive hold is charged to a death and has log cost at most \(\min(\log(1+A),r/i)\). Under the true real tilted path with base price-side surplus \(g\), the stage death odds for \(i\le k/2\) are at most \(d_i=C_A(i/k)^{1-A}\). Fix \(\delta\) so small that \(d_i A<1/2\) on \(i\le\delta k\). The conditional geometric moment at \(v_i=\min(\log(1+A),r/i)\) then costs at most \(\exp(C d_i v_i)\); summing the log costs gives at most \(C r\sum_{i\le\delta k} d_i/i\le C' r\). On the remaining stages the total log death charge is at most \(r/\delta\), deterministically, since there are at most \(k\) deaths. This proves (1) for arbitrary \(r\), without a fixed-order exponential-moment constant.

For the global order-statistic cutoff \(q=\exp[-(1+A)T]\) in the horizon-side \(k+g\) orientation, the exact beta Mellin ratio gives \(\mathbb E q^{\lambda r}= B(g+r,k)F_{g+r}/[B(g,k)F_g]\). The products in (1) cancel as
\[
 \frac{B(g+r,k)D_{g+r,k}}{B(g,k)D_{g,k}}
 =\frac{\Gamma(\lambda(g+r))}{\Gamma(\lambda g)}
        \frac{\Gamma(k+1+\lambda g)}{\Gamma(k+1+\lambda(g+r))}.
\]
For \(\lambda r\ge1\), \(\Gamma(z+\lambda r)/\Gamma(z)\ge z^{\lambda r}\) for \(z>0\), by Jensen on a \(\mathrm{Gamma}(z,1)\) variable. The only possible exceptional integer \(r\) is one, covered by the usual fixed-shift gamma ratio with a uniform constant. Hence
\[
          \mathbb E (kq)^{\lambda r}\le C^r\Gamma(\lambda(g+r))/\Gamma(\lambda g).
\]
Taking \(r=\lceil j/\lambda\rceil\) and using Lyapunov's inequality and the gamma growth bound gives \(\mathbb E(kq)^j\le C_1^j j!\) for every positive integer \(j\). Thus \(\mathbb E e^{c kq}\le C_2\).

The same assertion holds for the local cutoff \(q'=q e^{T_J/\lambda}\) after \(J=\lfloor k/2\rfloor\) stages. For \(j\le c_3 k\), Cauchy–Schwarz combines the \(2j\)-th global moments with \(\mathbb E e^{2j T_J/\lambda}\le e^{C j}\). Indeed the negatively tilted initial gaps are dominated for increasing observables by independent \(\mathrm{Exp}(k+g-i)\) gaps whose individual rates exceed \(k/2\). For \(j>c_3 k\), the pointwise \(q'\le1\) and \(k^j\le(e/c_3)^j j!\) suffice. In consequence
\[
                         \mathbb E e^{c'k q'}\le C'.               \tag{2}
\]

## Compactness at the correct mark scale

The conditional site deletion proof of `late_flat_negative_real_cutoff.md` gives the following uniform bound at every order \(r\), including arbitrary true incoming counts. Inserting \(r\) selected sites at fixed background, the energy increase is at most \(C\sum_{i=1}^r(S_i+D_i)\) using the same bounds on the rank factor and its discrete derivative as in that proof. The independent reference means of the active and waiting durations are bounded when \(q'\le q_0\). Jensen therefore bounds the conditional normalization below by \(c^r\), while the negative energy weight is at most one. The joint tilted survival probability of those particular sites is at most \((C(q')^\lambda)^r\). For \(q'>q_0\) enlarge \(C\) to make this trivial. Hence the conditional factorial moment of the actual count is at most \((Ck(q')^\lambda)^r\). The Newton expansion of the survivor polynomial, (2), and Young's inequality now imply, globally in complex \(w\),
\[
 |P_k(w/k^\beta)|\le \mathbb E\exp[C |w|(kq')^\lambda]
                      \le C'\exp(C'' |w|^{1/(1-\lambda)}).       \tag{3}
\]
In particular a common disk \(|w|\le c\) is zero-free: the difference from one is bounded by \(\mathbb E(e^{C|w|(kq')^\lambda}-1)\le C_3|w|\) there by the same exponential moment. The variables \(W_k=Q_k/k^\beta\) are tight and have locally uniform exponential moments, since \(e^{tW_k}= [1+(e^{t/k^\beta}-1)]^{Q_k}\).

Every weak subsequential limit of \(W_k\) is nonconstant. To verify this without assumptions on \(n/k\), let \(F_H\) be the hybrid infinite-cutoff transform with a half-rank prefix. The likelihood comparison in `late_flat_negative_real_cutoff.md` gives \(F_H/F_0\asymp_g1\), where \(F_0\) is on the saturated \(k\)-by-\(n\) board at the same price. The real surplus result gives \(F_g/F_0\asymp_{g,A}k^{g(1-\lambda)}\). Consequently, on every fixed compact subinterval of \(0<kq'<\infty\), the density in the variable \(kq'\) is bounded below by a strictly positive constant depending on the subinterval but independent of the board. Indeed the local beta representation gives the normalized density \(\lambda F_H q'^{g\lambda-1}(1-q')^{k-J-1}f(q')/[B(g,k-J)F_g]\); here \(|\log f(q')|\le Ckq'\) and \(f(0)=1\).

On intervals \(kq'\in[d,2d]\) with small fixed \(d\), the conditional first-moment upper bound gives a fixed positive probability of \(W_k\le1\) by Markov. On \(kq'\in[D,2D]\) with large fixed \(D\), the conditional mean lower bound is at least \(c D^\lambda\) on the \(W_k\) scale and its conditional second moment is at most \(C D^{2\lambda}+C D^\lambda\). Paley–Zygmund yields a fixed positive probability of \(W_k\ge2\) there. Both unconditional probabilities are therefore bounded below. Closed-set weak convergence preserves these two positive lower bounds for all limit laws.

Suppose that for a subsequence the nearest scaled zero tended to infinity. Extract \(W_k\Rightarrow W\) on that sequence, and then a locally uniform analytic limit of the scaled polynomials using (3). On the real line their limit is \(\mathbb E e^{wW}\): multiply \(W_k\) by \(k^\beta\log(1+w/k^\beta)\to w\), using uniform exponential integrability. The entire limit has finite order by (3) and is zero-free by Hurwitz, since its value at zero is one. The zero-free case of Hadamard factorization therefore makes it \(e^{P(w)}\) for a polynomial \(P\) real on the real axis, normalized at zero. But for \(s>0\) its negative real logarithm lies between \(-s\mathbb E W\) and zero by Jensen and positivity. Thus \(P\) is linear, which would make \(W\) deterministic. The two separated positive-probability sets contradict this. This proves the matching upper radius bound.
