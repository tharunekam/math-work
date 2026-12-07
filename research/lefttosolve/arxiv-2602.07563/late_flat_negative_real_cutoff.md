# Nonperturbative real cutoff control at negative physical prices

Fix a real compact interval \(K\subset(-1,0)\), and fix \(0<\delta<1/2\). In the genuine variable-price suffix of `late_flat_genuine_bounded_gap.md`, let \(a=mu/k\in K\), \(\delta k\le J\le(1-\delta)k\), \(n\ge k\), and \(0<q\le q_0<1\). The number of ordinary births is \(B=k-J-1\). For any physical incoming distribution from the true real-tilted prefix, its full conditional beta multiplier \(f(q)\) has
\[
                    |\partial_q\log f(q)|\le C_{K,\delta,q_0} k .
\]
This is a bound at the nonperturbative physical value of the deviation price. It does not require the incoming polynomial to have controlled complex roots. In fact with the deviation \(a\) replaced by any separate \(\eta\le0\) in the interaction, the log derivative of the conditional residual alone is bounded by \(C k |\eta|\), uniformly on every fixed bounded interval of these deviation prices. All counts and the incoming immediate tag below are conditioned first, and the final mixture remains positive.

Write \(\lambda=1/(1-a)\in(1/2,1)\), and use \(r=e^{-v}\) for the flat-conjugated clock. An ordinary site has independent uniform coordinates \(U,H\) in \([0,1]\). Its birth location \(r_i\in[q,1]\) is specified by
\[
 U=U_q(r_i),\qquad U_q(r)=r^{\lambda-1}(r-q)/(1-q).
\]
Conditional on birth, its uncapped death location is \(d_i=aq+(r_i-aq)H\). The site is active precisely on \(\max(q,d_i)<r<r_i\). Indeed the flat-tilted conditional survival after birth is \((r-aq)/(r_i-aq)\). These formulas include every cutoff atom by allowing \(d_i<q\). Initial sites use \(r_i=1\) and the same independent death coordinates.

Let \(R(r)\) count unarrived ordinary sites, \(A(r)\) count active sites, \(h(l)=l/(n-l)\), and
\[
                        V=\int_q^1 A(r)h(R(r))\,dr/r.
\]
The normalized residual weight is \(\exp(\eta\lambda V)\), with the physical choice \(\eta=a\). The tilted one- and two-site marginals are dominated by a constant times the corresponding untilted product law, uniformly in all other sites. To see this delete the indicated sites from the energy, retaining the same denominator parameter \(n\). Each site's insertion increases the nonnegative energy by at most \(C_\delta(D_i+S_i)\), where \(S_i=\log(1/r_i)\) and \(D_i\) is its actual active duration in the \(v\) clock. The bound follows from \(h(B)\le1/\delta\), \(k\max_{l<B}(h(l+1)-h(l))\le C_\delta\), and the fact that a site's donor activity lasts only until its birth. The total over a pair obeys the same sum bound by inserting the sites consecutively. Under the independent flat law, \(S_i,D_i\) have uniformly bounded means: the birth density on \([0,L]\) is bounded by \(C e^{-\lambda S}\), and the conditional active-duration tail before the cutoff is at most \((1+|a|)e^{-d}\). At a fixed background configuration the conditional normalizer of the added weight is thus at least an absolute positive constant by Jensen. Since the weight itself is at most one, the marginal domination follows. Initial counts can be any integer from zero to \(J\) and all these constants are uniform in that count.

At fixed \(U,H\),
\[
  \partial_q r_i=\frac{r_i(1-r_i)}{\lambda(1-q)(r_i-aq)},\qquad
  \partial_q d_i=a(1-H)+H\partial_q r_i.
\]
Both derivatives are uniformly bounded on the stated ranges. For each fixed \(q\), ties between moving event points have measure zero (the initial births at one are fixed). At the lower endpoint there are no unarrived births, so its derivative term vanishes. At a moving ordinary birth \(r_i\), the jump in \(A h(R)\) is at most \(C_\delta(R_{-i}(r_i)+A_{-i}(r_i))/k\); this uses \(h(R_{-i})\le C_\delta R_{-i}/k\) and the discrete first difference bound. At a death \(d_i>q\) the jump is at most \(C_\delta R_{-i}(d_i)/k\). Therefore the absolute energy derivative is bounded by a sum over ordered pairs of distinct sites of terms of the form \(C_\delta k^{-1} X^{-1}\) times the required other-site activity or donor indicator, with \(X=r_i\) or \(d_i>q\).

The ordinary birth density on the \(r\) axis is \(\lambda r^{\lambda-2}(r-aq)/(1-q)\le C r^{\lambda-1}\). Its uncapped death location on \(d>q\) has density at most \(C\int_d^1 r^{\lambda-2}\,dr\le C_K d^{\lambda-1}\), by the uniform conditional density \(1/(r-aq)\). Initial death locations have uniformly bounded density. An ordinary donor or active-state probability at level \(r\) is at most \(C_K r^\lambda\), by the preceding exact formulas or the integrated mask formulas of the sector lemma. The analogous initial active probability is bounded by \(C r\). The two-site domination now bounds each pair expectation by
\[
                C\int_0^1 r^{2\lambda-2}\,dr=C/(2\lambda-1),
\]
uniformly for \(a\in K\). Summing over pairs and dividing by \(k\) bounds the Gibbs mean of \(|\partial_q V|\) by \(Ck\). At any fixed positive \(q\), differentiation of the finite-dimensional integral is justified locally by the bounded one-sided jump derivatives away from zero; for instance all terms are bounded by a finite rank-dependent constant times \(1/q\) and each configuration is locally Lipschitz. This proves the asserted conditional residual bound.

For \(h\) incoming actual survivors the flat initial factor is \(\lambda^{h+1}(1-aq)^{h+1}\), whose logarithmic derivative is \(O(k|a|)\). The physical prefix weights of all such counts are nonnegative at the real tilt. The log derivative of their unnormalized sum is a convex combination of their individual log derivatives, proving the statement for the full physical cutoff multiplier. Positivity also gives continuity down to \(q=0\) by the same independent uniform construction for fixed rank.

The comparison uses only the sign of the true deviation interaction and two-site reference probabilities. It gives no complex neighborhood by itself: the domination of conditional densities used here depends on positivity.

## Genuine terminal mark zeros approach the physical mark at every negative center

Fix \(-1<a<0\). On every sequence \(m=k+g\), \(1\le g=o(k)\), \(k\to\infty\), and arbitrary \(n\ge k\), define the physical normalized marked polynomial
\[
       P_k(y)=\frac{\mathbb E[e^{an C_{k,m,n}}(1+y)^{Q_k}]}{F_{k,m,n}(an)}.
\]
The expectation uses the physical queue joint law of cost and survivors, with horizon side \(m\). Thus the Wästlund variable is \(u=ak/m\to a\). For every fixed real \(-1<y\le0\),
\[
                k^{-1}\log P_k(y)\longrightarrow 0,
\]
whereas for every fixed real \(y>0\),
\[
                \liminf k^{-1}\log P_k(y)>0. \tag{4}
\]
In particular the distance of the nearest terminal-mark zero to \(y=0\) tends to zero. All constants in the argument can be chosen uniformly on compact negative-price intervals. Consequently the same conclusion holds with the normalized physical spectral argument fixed exactly at any real \(u_0\in(-1,0)\), by taking \(a_k=m u_0/k\to u_0\), and also for any sequence in a compact subinterval there. This includes the nearly square regime in which both positive surpluses diverge. It is a failure of the auxiliary terminal-mark neighborhood at actual negative spectral arguments. Its conclusion concerns roots in the survivor mark, not roots in the spectral argument.

Choose \(J=\lfloor k/2\rfloor\) so the nonperturbative bounds above hold. At a fixed count \(h\le J\) at the suffix entry and fixed small positive \(q\), let \(\mathbb E_q^G\) be the normalized real flat-plus-residual Gibbs law of the sites. Uniformly in \(h\) and small \(q\), the surviving count satisfies
\[
            c k q^\lambda\le\mathbb E_q^G Q_k\le C k q^\lambda. \tag{5}
\]
For the upper bound, use the one-site deletion domination above. Under the reference product law the ordinary terminal survival mass is
\[
 \frac{\lambda\alpha q}{1-q}\int_0^L e^{(1-\lambda)S}dS\le C q^\lambda,
\]
and the corresponding initial-tag mass is \(\alpha q/(1-aq)\le Cq\). For the lower bound an ordinary site has unperturbed probability at least \(c q^\lambda\) of birth in \([L-1,L-1/2]\) and survival to \(L\), by restricting the same integral. On that event its own active duration is at most one. Its energy insertion is now bounded above by \(C[1+k^{-1}\int A_{-i}(v)dv]\), since all donor effects have coefficient at most \(C/k\). Conditional on the other sites its normalized Gibbs probability of the event is at least \(c q^\lambda\exp[-C k^{-1}\sum_{j\ne i}D_j]\), because the insertion denominator is at most one. Each other active duration has bounded Gibbs mean by the one-site domination. Jensen and summation over \(B\asymp k\) ordinary labels prove the first inequality. The bounds remain true for the actual positive mixture of initial counts.

Write \(F_H\) for the hybrid horizon queue transform: retain the true prefix horizon rates \(m-i\) through \(J\), then use rates \(k-i\) in all suffix stages and run the last stage to extinction. Keep the very same physical prices \(an/(n-k+i)\) throughout. In the cutoff notation the uncapped conditional scalar is exactly \(F_H=\lambda^b E_J(a/\alpha)Z(0)\). Indeed at infinite suffix time the ordered ordinary birth labels before the flat change of clock are iid rate-one exponentials, whose successive spacings are the rates \(k-i\); all tags are fully paid. For the physical tilt with terminal mark \(y\), the scalar divided by \(F_H\) thus equals
\[
 \frac{\lambda}{B(g,b)}\int_0^1 q^{g\lambda-1}(1-q)^{b-1} f(q)\,\mathbb E_q^G(1+y)^{Q_k}dq . \tag{6}
\]
Here \(f(0)=1\), and \(|\log f(q)|\le Ckq\) for small real \(q\) by the nonperturbative result just proved. The expectation includes the count mixture. This argument uses physical positivity in place of any factorization of the prefix roots.

We require that the actual unmarked scalar differs from \(F_H\) by at most a subexponential factor. First compare \(F_H\) with the saturated \(F_S=F_{k,k,n}(an)\). Their Radon–Nikodym factor at the underlying gap law is
\[
 \prod_{i=1}^J\left(1+\frac g{k-i}\right)e^{-g T_J},\qquad T_J=\sum_{i=1}^J E_i .
\]
The constant's logarithm is \(O(g)\). Under the true saturated Gibbs law at the negative tilt, \(\mathbb E T_J\le\sum_{i\le J}1/(k-i)=O(1)\). Indeed at fixed independent lifetimes the total positive reward is nondecreasing in every gap: by the decreasing stage prices it is, for a tag, a nonnegative combination of its lifetime and the minima of that lifetime and successive gap sums. The negative exponential weight averaged over all lifetimes is therefore nonincreasing in each gap. The covariance inequality for oppositely monotone functions under a product measure gives the bound. Jensen applied to \(e^{-gT_J}\) implies \(|\log F_H-\log F_S|\le Cg\). Second, saturated subboard containment at the same negative spectral parameter gives
\[
                  F_S\le F_{k,m,n}(an)\le {k+g\choose g}F_S.
\]
This follows by coupling the boards and using the uniform choice of matched rows under the tilted law, as in `SATURATED_NEGATIVE_PHYSICAL_FREE_ENERGY.md`. Since \(g=o(k)\), the logarithm of this binomial coefficient is \(o(k)\). Consequently \(\log(F_{k,m,n}(an)/F_H)=o(k)\).

For a fixed sufficiently small \(d>0\), keep \(q\) only in \([d,2d]\) in (6). The beta factors apart from \((1-q)^{b-1}\) have lower logarithm \(-o(k)\) there: \(g=o(k)\), \(d\) is fixed and \(B(g,b)^{-1}\ge1\). The negative logarithm from \((1-q)^{b-1}f(q)\) is at most \(Ckd\). For \(-1<y<0\), Jensen and the upper bound in (5) bound the logarithm of the conditional mark expectation below by \(-C_y k d^\lambda\). Taking the liminf, then \(d\downarrow0\), gives zero as a lower bound; monotonicity \(P_k(y)\le1\) gives the upper bound. For \(y>0\), Jensen and the lower bound in (5) now give a lower bound of \(c k d^\lambda\log(1+y)\) for that log. Since \(\lambda<1\), taking \(d>0\) sufficiently small, depending only on \(a,y\), makes this strictly exceed the \(Ckd\) loss. Dividing by the actual unmarked scalar, within \(e^{o(k)}\) of \(F_H\), proves (4).

Finally if an infinite subsequence had no mark zero on \(|y|<r\) for some fixed \(0<r<1\), choose its normalized analytic logarithms \(k^{-1}\log P_k(y)\) centered at zero. Their real parts are bounded above by \(\log(1+r)\) since \(Q_k\le k\) under the positive physical tilt. Borel–Carathéodory and Montel give a locally uniformly converging subsequence on the disk. Its holomorphic limit vanishes on the negative half of the real interval, so identically. The positive lower limit (4) contradicts this. This completes the obstruction.

## Power-law upper bound on the nearest genuine terminal-mark zero

For fixed \(a=-A\in(-1,0)\), put \(K_0=k/g\to\infty\), \(L_0=1+\log K_0\), \(p=1/(1-\lambda)=(1+A)/A\), and let \(d_k\) be the nearest-mark-zero modulus. Then
\[
                     \limsup\frac{\log d_k}{\log K_0}\le-\frac{A}{1+A}. \tag{7}
\]
The same conclusion holds for \(a_k\to-A\) and in particular at the exactly fixed normalized argument \(u=-A\).

The comparison of \(F_H\) with the full scalar in fact gives \(|\log[F_{k,m,n}(an)/F_H]|\le Cg L_0\), by the standard binomial upper bound. For \(-1/2\le y\le0\), restrict (6) to \([d,2d]\) with \(d=K_0^{-1/\lambda}\). The beta lower bound including the interval length now loses at most \(C g L_0\) in the log. One has \(kd^\lambda=g\), \(kd\le g\). Thus
\[
                         0\ge\log P_k(y)\ge-Cg L_0. \tag{8}
\]
For \(0<y\le y_0\) use \(d=c_1 y^p\) for a sufficiently small fixed \(c_1>0\): \(c d^\lambda\log(1+y)-C d\ge c_2 y^p\) because \(p\lambda+1=p\) and \(\lambda<1\). The log loss from the beta density and interval length is bounded by \(C g(1+|\log y|)\) (again \(B(g,b)^{-1}\ge1\)). Consequently
\[
               \log P_k(y)\ge c_2 k y^p-C g(L_0+|\log y|). \tag{9}
\]
The constants may be chosen uniformly when \(a\) varies in a compact subinterval of \((-1,0)\), using its actual \(p\) in the formula.

Take \(0<\gamma<1/p\). Suppose an infinite subsequence is mark-zero-free on \(|y|<R=K_0^{-\gamma}\). Let \(H(z)=\log P_k(Rz)\) be centered at zero. On \(|z|<1\), \(\Re H\le k\log(1+R)\le kR\). Borel–Carathéodory gives \(|H|\le CkR\) on \(|z|\le1/2\). On the negative slit \([-1/2,0]\), (8) gives \(|H|\le CgL_0\). The two-constants theorem applied to the subharmonic \(\log |H|\) on the disk of radius \(1/2\) cut along its negative radius now gives, for fixed \(0<\theta<1/2\),
\[
 |H(\theta)|\le (C g L_0)^{1-h(\theta)}(C kR)^{h(\theta)},
 \qquad h(\theta)=\frac4\pi\arctan\!\sqrt{2\theta}.
\]
For the stated harmonic measure take the principal map \(z\mapsto\sqrt{2z}\) to the unit right half-disk. The harmonic extension of one on its semicircle and zero on its imaginary diameter is \((4/\pi)\Re\arctan w\). This can also be verified by the odd Taylor series or the boundary identity \(\Re\arctan w=\pi/4\) on the right unit semicircle. The corner endpoints are immaterial.

From (9), since \(\gamma p<1\), \(H(\theta)\ge c_3 k R^p\) for all sufficiently large \(K_0\). Taking logs after dividing both sides of the harmonic upper bound by \(g\) would require \(1-\gamma p\le h(\theta)(1-\gamma)\) in the limit. But \(h(\theta)\to0\) as \(\theta\downarrow0\). This contradiction proves (7) by taking \(\gamma\uparrow1/p\). Variable \(p_k\to p\) changes only an \(o(1)\) in these exponents.

## The exponent is sharp for a constant-price suffix from the first birth

Keep \(g\) fixed and put \(a=-A\), \(\alpha=1+A\), \(\lambda=1/\alpha\). For a completely flat queue the earlier marked identity at the physical mark simplifies to
\[
 E_k(y)=C_{k,g}\alpha^{-k}\int_0^1 t^{g-1}[1+(A+\alpha y)t^\alpha]
 \,[1-t^\alpha+(\alpha/A)y(t-t^\alpha)]^{k-1}dt.
\]
Set \(t=k^{-1/\alpha}x\) and \(y=c k^{-(1-1/\alpha)}\). Locally uniformly in complex \(c\),
\[
  \frac{E_k(y)}{E_k(0)}\longrightarrow
  G(c)=\frac{\alpha}{\Gamma(g/\alpha)}
                \int_0^\infty x^{g-1}e^{-x^\alpha+(\alpha/A)cx}dx.
\]
For example on bounded \(c\)-sets the powered bracket's modulus is at most \(\exp[-(1-1/k)x^\alpha+C x]\), an integrable majorant for \(k\ge2\). The entire function \(G\) has finite order at most \(\alpha/(\alpha-1)\) by Young's inequality. It has a zero: otherwise the zero-free case of Hadamard factorization would give \(G=e^P\) for a polynomial \(P\), incompatible with \(G(-s)\sim C s^{-g}\) as real \(s\to\infty\), obtained by scaling \(x\mapsto x/s\) in the integral. Also \(G(0)=1\). Hurwitz and Rouché thus give convergence of \(k^{1-1/\alpha}\) times the least modulus of a flat terminal-mark zero to the positive finite least modulus of a zero of \(G\). Hence the exponent in (7) cannot be improved uniformly over all true finite boards: at each rank, by taking finite \(n\to\infty\) the matching prices \(an/(n-k+i)\) tend to \(a\) at every stage, and the finite physical recursion gives coefficient convergence to the flat polynomial. One can choose such a sequence of integer \(n\) so the scaled least-zero radii differ by \(o(1)\).
