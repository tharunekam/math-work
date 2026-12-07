# A logarithmically wider physical negative spectral tube with bounded positive surplus

Fix \(G<\infty\), \(\epsilon>0\), and a compact interval \(K\subset(0,1/8]\). For boards \(m=k+g,n=k+h\) with \(0\le g\le G\) and \(0\le h\le k^{1-\epsilon}\), at every stage-price center \(a=-A\), \(A\in K\), the actual size-\(k\) transform is nonzero on
\[
              z=n(-A+it),\qquad |t|\le c_{K,G,\epsilon}\sqrt{\log(k+1)/k} . \tag{1}
\]
This enlarges the previous physical variance width by an unbounded factor. In the normalization \(u=kz/(mn)\) the strip is multiplied by \(k/(k+g)\), which tends to one uniformly. For the qualitative version let \(g\) remain bounded and let \(h=o(k)\) have any rate. Then every fixed \(T\) works in \(|t|\le T/\sqrt{k}\) for all sufficiently large ranks, or equivalently the strip width times \(\sqrt{k}\) tends to infinity along each such shape sequence. This theorem does not establish a fixed off-origin negative tube.

Use the real transposed path, the hold factors, and the exponential bound on weighted deaths from `late_flat_negative_surplus_residue.md`. The comparison here is between a board with bounded positive surplus and the actually saturated board at the same long dimension and same unscaled spectral parameter. All rates below are uniform for \(A\in K\), or on a slightly larger compact subinterval of \((0,1)\) for the real estimates.

## Incremental surplus moments for the global cutoff

If \(F_s(a)=F_{k,k+s,N}(aN)\) at a real negative \(a=-A\), then for any fixed positive integer \(r\), uniformly in \(s\ge0\) and \(N\ge k\),
\[
 \frac{F_{s+r}(a)}{F_s(a)}\asymp_{K,r}
      (1+k/(1+s))^{r(1-\lambda)},\qquad \lambda=(1+A)^{-1}.       \tag{2}
\]
The proof of the weighted death bound on the tilted transposed path applies also at base surplus \(s\), because its nonnegative prices \(N/(i+s)\) are decreasing and at most \(N/i\). The new hold ratio, relative to that base, is
\[
 R(b)=\frac{1+r/(i+s)}{1+r/(i+s+A i b)},\quad b=Nq/[i(N-i+q)] .
\]
Its log and its derivative in \(b\) are bounded by \(C_r/i\), uniformly in \(s\). As before the ratio of the path product to \(\prod_i R(1)\) has log of modulus at most \(C_r\sum D_i/i\); the uniform exponential moment gives both scalar comparisons. Finally
\[
 \log\prod_i R(1)=r\sum_{i=1}^k [1/(i+s)-1/((1+A)i+s)]+O_r(1)
     =r(1-\lambda)\log(1+k/(1+s))+O_{K,r}(1).
\]
The last identity follows by separate decreasing integral comparisons and \(|\log(1+k/(1+\lambda s))-\log(1+k/(1+s))|\le C_K\).

In the global flat-conjugated cutoff with horizon surplus \(s\ge1\), the cutoff moment of order \(r\lambda\) is exactly \(F_{s+r}B(s+r,k)/(F_s B(s,k))\): the conditional entire integrand apart from \(q^{s\lambda-1}\) does not depend on \(s\). Thus for \(s\le k\),
\[
                \mathbb E q^{r\lambda}\le C_{K,r}[(s+1)/k]^{r\lambda}. \tag{3}
\]
This identity is for the *actual real tilted* path and global cutoff \(q=e^{-T/\lambda}\), \(T\) its total time. To control the terminal survivor count \(Q\) at the horizon-side surplus \(h\), apply (3) with the other dimension \(N=k\): the tilt on the reference board is \(-An\), so in this orientation the rescaled terminal price is \(-A n/k\). Denote its corresponding reciprocal by \(\lambda_1\). For \(h=o(k)\), \(\lambda_1\) is bounded away from both zero and one uniformly for \(A\in K\). In the suffix after \(J=\lfloor k/2\rfloor\), the local cutoff is \(q'=q e^{T_J/\lambda_1}\). The elapsed time \(T_J\) has uniformly bounded exponential moments of each fixed order for all sufficiently large ranks: the physical negative tilt has a nonincreasing gap likelihood by the lifetime-minima formula, so its increasing moments are bounded by those of the product of the unweighted \(\mathrm{Exp}(n-i)\) horizons through \(J\). Cauchy–Schwarz with the \(2r\) version of (3) yields \(\mathbb E (q')^{r\lambda_1}\le C_r[(h+1)/k]^{r\lambda_1}\).

The fixed-suffix upper bound in `late_flat_negative_real_cutoff.md` extends to any fixed number \(r\) of distinct tested sites. Removing all of them bounds the change of energy by the sum of their individual \(C(D_i+S_i)\) bounds. Jensen gives an absolute lower conditional normalizer depending only on \(r,K\), and the conditional joint tilted survival probability is at most \(C_r(q')^{r\lambda_1}\) for \(q'\le q_0\). For \(q'>q_0\) the trivial bound of one is also at most \(C_r(q')^{r\lambda_1}\). Distinct-site counting therefore gives for every fixed integer \(r\)
\[
 \mathbb E (Q/k)^r \le C_r\left([(h+1)/k]^{r\lambda_1}+k^{-r}\right). \tag{4}
\]
To pass from factorial to ordinary moments, sum the lower factorial degrees and use \(k[(h+1)/k]^{\lambda_1}\ge1\). In particular \(Q/k\to0\) in probability for arbitrary \(h=o(k)\). If \(h\le k^{1-\epsilon}\), choose \(d>0\) sufficiently small in terms of \(\epsilon,K\); by taking \(r\) large, \(\Pr(Q>k^{1-d})=O_N(k^{-N})\) for any fixed \(N\). For \(h=0\) the terminal survivor number is zero by construction.

## Concentration of square paths with death-stage marks

In the zero-surplus square at tilt \(-Ak\), let \(\mu=k^{-1}\sum_i D_i\delta_{i/k}\), a probability measure since all \(k\) labels die. Its mean measure is \(M_k\), also depending on \(A\). For any real 1-Lipschitz \(\phi\) with \(\phi(0)=0\), the square law satisfies
\[
 \Pr\left(\left|\int\phi(d\mu-dM_k)\right|>v\right)\le 2e^{-c_K k v^2},\quad 0<v<c'_K. \tag{5}
\]
Indeed insert \(e^{w\phi(i/k)}\) on each death at stage \(i\). In the real-centered endpoint representation in `SATURATED_NEGATIVE_REAL_TUBE.md`, this changes \(K_i\) in the integrated death contribution to \(K_i e^{w\phi_i}\) because death in that stage is multiplied by this constant. The transport's homogeneous survival factor and its \(q_l\) are unchanged. The uncensored last site's factor is \(K_k e^{w\phi_k}\); all bare cumulative masses become \(b_i e^{w(\phi_i-\phi_k)}\). Their increments change by a relative \(O_K(|w|)\), uniformly in all labels: on the square \(b_i=(1+A)i/(i+Ak)\) and \(b_i-b_{i-1}\ge c_K/k\), whereas \(|\phi_i-\phi_{i-1}|\le1/k\). The immediate masses also change by a relative \(O(|w|)\). Thus the previously verified deletion proof applies verbatim when \(|w|\le c_K\): it uses only the stated small relative complex errors in the bare masses and the unchanged positive reference rates. The marked transform is nonzero on a common disk. Under the normalized positive tilted law its modulus is at most \(e^{k|w|}\) since \(|\phi|\le1\). The Carathéodory coefficient bound on its normalized analytic log gives a centered real log moment at most \(C_K k w^2\) on a smaller interval. Exponential Markov at both signs proves (5).

The resulting Wasserstein concentration, in the distance \(W_1\) on \([0,1]\), is
\[
                 \Pr(W_1(\mu,M_k)>v)\le \exp(C/v-c_Kkv^2) \tag{6}
\]
for small \(v\). For completeness, the 1-Lipschitz functions anchored at zero have a sup-norm net at error \(v/4\) of size at most \(e^{C/v}\). Sample on a mesh of order \(v\) and round values to multiples of the mesh; the next rounded value has only a bounded number of possibilities. Choose a representative in the original Lipschitz class for each occupied cell and refine the mesh by a fixed factor. The dual representation of the distance and (5), by union bound, give (6).

The deterministic mean also has a small right tail:
\[
                   M_k([1-v,1])\le C v(1+|\log v|),\qquad 2/k\le v\le1/4. \tag{7}
\]
To see this on the square, factor the constant flat negative tilt \(-A\) over every complete lifetime. Under the new baseline the lifetimes are iid \(\mathrm{Exp}(1+A)\), independent of gaps. The residual nonnegative price per tag at stage \(l<k\) is \(c_l=A(k-l)/l\), in exponent \(-\sum c_l\times\text{occupation}\). For each gap its positive residual reward has slope between zero and \(lc_l=A(k-l)\), by the usual decreasing-price minima representation. Hence the real tilted gap marginal relative to independent \(\mathrm{Exp}((1+A)(k-l))\) is increasing in each gap: the change in its integrated negative log weight has slope bounded below by \(-A(k-l)\). For fixed gaps the residual negative law of each lifetime is reweighted by a nonincreasing function, so its survival to stage \(j\) is at most \(e^{-(1+A)\sum_{l=t}^j E_l}\) for a birth at \(t\). The gap likelihood comparison and oppositely monotone covariance now bound the survivor probability by \(\prod_{l=t}^j(k-l)/(k-l+1)=(k-j)/(k-t+1)\). Summation over \(t\le j\) bounds the expected survivors by \(C(k-j)(1+\log(k/(k-j)))\). All deaths in the terminal \(vk\) stages come from such survivors or one of the at most \(vk+O(1)\) further births, proving (7).

## Transferring square concentration to a positive horizon surplus

Let \(\mathbb P_h\) be the real tilted path law on the boundary board with horizon \(n=k+h\) and prices \(-An/i\), before adding the bounded price-side surplus \(g\). Complete its death count measure to a probability \(\mu_h\) by placing all \(Q\) terminal survivors at the location 1: this appends the square's compulsory terminal deaths. For any event of the resulting complete path on \(Q\le L\), its probability is at most
\[
            (k+1){k+h\choose h}\exp[C_K h+C_K L]\;
                        \Pr_{\rm square}(\text{complete path event}). \tag{8}
\]
Before the last stage a death factor on the physical tilted path is \(q/(n-i+q+A n q/i)\); it is no larger than the square factor. The analogous horizon factor is at most its square value times \((n-i)/(k-i)\), and the product of these over \(i<k\) is at most the displayed binomial. In the last stage compare each actual death with a square death factor \(1/(1+A)\); its absolute positive weight is no larger. The final finite horizon factor is at most one, so completing the remaining \(Q\) square deaths costs at most \((1+A)^Q\). Each complete path has at most \(k+1\) preimages, indexed by where the last finite horizon struck. The ratio of square to boundary normalizers is at most \(e^{C_K h}\): real subboard monotonicity gives \(F_{k,k,k+h}(-An)\ge F_{k,k,k}(-An)\), and the latter differs in log from \(F_{k,k,k}(-Ak)\) by at most \(2Ah\), by the square mean bound \(\mathbb E C\le2\) and decreasing real tilted mean. This proves (8).

For \(h\le k^{1-\epsilon}\), combine (4), (6), (8) with \(L=k^{1-d}\). For some fixed \(0<\beta<1/3\) depending on \(K,\epsilon\) and chosen so \(2\beta<\min(d,\epsilon)\), the result is
\[
                   \Pr_h(W_1(\mu_h,M_k)>k^{-\beta})=O_N(k^{-N}) \tag{9}
\]
for every fixed \(N\). For arbitrary \(h=o(k)\), \(W_1(\mu_h,M_k)\to0\) in probability uniformly on a chosen shape sequence: for each fixed tolerance in (6), impose \(Q\le\delta k\) with a sufficiently small fixed \(\delta>0\) to absorb the comparison exponential in (8). The probability of the complement tends to zero by (4), while \(\log {k+h\choose h}=o(k)\).

## Concentration of the bounded price-side shape correction

Under \(\mathbb P_h\), let \(L_g\) be the actual path log likelihood for replacing the zero price-side surplus by \(g\), *after* subtracting \(\sum_i\log[(i+g)/(i+\lambda g)]\). As shown in the pathwise proof of (1) in `late_flat_negative_surplus_residue.md`, \(|L_g|\le C_G\sum_iD_i/i\), with all fixed exponential moments bounded. We prove that for a bounded deterministic \(s_k\), possibly depending on both shapes and \(A\),
\[
            \mathbb E_h|L_g-s_k|\le C k^{-c} \quad(h\le k^{1-\epsilon}). \tag{10}
\]
When \(h=o(k)\), the same difference tends to zero, with an unspecified rate. Here and below constants may depend on \(K,G\), and in the polynomial statements also on \(\epsilon\).

Choose \(0<d<1/8\), initially treating it as fixed, and take a smooth \(\psi\) equal to one on \([2d,1-2d]\), zero off \([d,1-d]\), between zero and one, with derivative bounds \(C d^{-j}\) through order two. Multiply all terms in \(L_g\), including its subtracted deterministic terms, by \(\psi(i/k)\) at their stages, giving \(L_{g,\psi}\). At stages \(i\le2dk\), by the same single-hold and cumulative-previous-death bounds as before the expected absolute dropped log correction is at most
\[
      C\sum_{i\le2dk}\mathbb E_h D_i/i\le C d^{1-A},
\]
for \(dk\ge2\), using the death-odds estimate. For \(i\ge(1-2d)k\) the dropped amount is bounded by \(C[d+\mu_h([1-2d-1/k,1])]\), because each hold and each deterministic subtraction cost at most \(C/k\). For \(d\ge2/k\), a Lipschitz cutoff of the indicator, (7), and (9) bound the mean tail mass by
\[
           C d(1+|\log d|)+C k^{-\beta}/d+O_N(k^{-N}).
\]
In the qualitative case its limsup at fixed \(d\) is at most \(C d(1+|\log d|)\) by convergence in probability of the bounded Wasserstein distance.

Here is a direct deterministic continuity estimate for the bulk part, allowing even possible atoms in the mean death profile. Put \(x=i/k\), \(z=q/k\), \(c_0=n/k\in[1,2]\), and on the support of \(\psi\) set
\[
 f(x,z)=\frac{A b}{x(1+A b)},\qquad b=\frac{c_0 z}{x(c_0-x+z)},\qquad
 U(x,z)=\psi(x)\int_0^z f(x,v)\,dv .
\]
Extend \(U\) by zero near both endpoints. Its derivatives through order two and the needed first derivatives of \(\psi f\) are at most \(C d^{-30}\) on \(0\le x,z\le1\): on \([d,1-d]\) the simplified denominator of \(f\) is \(x[x(c_0-x+z)+A c_0z]\ge d^3\), and each differentiation introduces at most one more denominator. At a hold on this bulk interval,
\[
       \psi(x)\log R_{iq}(g)=(g/k)\psi(x) f(x,z)+O_G(k^{-2}d^{-2}).
\]
There are at most \(2k\) holds. At a stage, the held population is the one just before each death, and then the population at the advance to the next stage; at zero population adding a fictitious hold has exactly zero log weight since \(f(x,0)=0\). All smooth bulk terms ignore the final completion added to \(\mu_h\).

For \(x_i=i/k\) let \(z_i=x_i-\mu_h([0,x_i])\), the post-death population at the stage's horizon, divided by \(k\). The path through stage \(i\) consists of downward steps in \(z\) of \(1/k\) per death at fixed \(x_i\), followed by one diagonal step \((x,z)\mapsto(x+1/k,z+1/k)\) to the next birth. Telescoping changes in \(U\) along this path with Taylor's bound, and using its vanishing near the beginning and end, gives
\[
 \frac1k\sum_{\rm death}\psi(x) f(x,z_{\rm before})
   = \frac1k\sum_i[U_x+\psi f](x_i,z_i)+O(d^{-30}/k).
\]
Adding the horizontal holds contributes a second sum of \(\psi f(x_i,z_i)/k\). Let \(z_\mu(x)=x-\mu_h([0,x])\) and \(z_M(x)=x-M_k([0,x])\). Both are nonnegative; the counts through stage \(i\) never exceed \(i\) even after final completion. On each grid interval \(z_\mu(x)-z_i=x-x_i\), and the same holds for the mean grid measure. The Riemann error is therefore \(O(d^{-30}/k)\). The one-dimensional identity \(\int_0^1 |z_\mu-z_M|dx=W_1(\mu_h,M_k)\) and the derivative bounds give
\[
 |L_{g,\psi}-s_{k,d}|\le C d^{-30}[W_1(\mu_h,M_k)+1/k],
\]
where
\[
 s_{k,d}=g\int_0^1 [U_x+2\psi f](x,z_M(x))dx
             -\sum_i\psi(x_i)\log[(i+g)/(i+\lambda g)].
\]
The bound is deterministic. For \(h\le k^{1-\epsilon}\) take \(d=k^{-\beta/100}\); (9), the bound \(W_1\le1\), and the two end estimates prove (10) with some \(c>0\). The deterministic \(s_k=s_{k,d}\) is bounded because \(\mathbb E_h|L_g|\) is. For the qualitative case use a diagonal choice \(d\downarrow0\) sufficiently slowly along the given sequence, taking the limsup at each fixed \(d\) first. The same boundedness and convergence follow.

After the deterministic product has been divided out, the price-surplus tilted path distribution has Radon–Nikodym factor \(e^{L_g}/\mathbb E_h e^{L_g}\) relative to \(\mathbb P_h\). Equation (10) and the uniform fixed exponential moments imply that the total variation distance is \(O(k^{-c'})\) for some \(c'>0\), and is \(o(1)\) in the qualitative case. For example split at \(|L_g-s_k|\le k^{-c/2}\) and apply Cauchy–Schwarz using a fixed exponential moment and Markov on its complement. Jensen bounds the normalizer away from zero. The conditional path law on the boundary board is thus close to the actual two-surplus tilted path law despite the logarithmic scalar change of partition function.

## Spectral conclusion

On a given path use common independent standard exponentials for the holding rewards under the two tilted laws. The positive normalized cost \(Y=nC\) has per-hold means \(b/(1+A b)\) and \(b/(1+g/i+A b)\), respectively. Their differences are bounded by \(G/i\), including the trivial case of an empty hold. Hence the expected absolute coupled cost difference under \(\mathbb P_h\) is at most \(C_G(1+\log k)\), by one mandatory hold per stage, at most \(D_i\) further holds, and (3) of the path comparison. This and total variation show that the two real-tilted characteristic functions satisfy
\[
              |\varphi_g(t)-\varphi_0(t)|\le C k^{-c'}+ C |t|(1+\log k), \tag{11}
\]
with \(o(1)\) in place of \(C k^{-c'}\) in the qualitative case.

For the saturated boundary board itself, the known physical negative-real tube gives a common complex disk about \(-A\) in the coordinate \(a=z/n\), uniformly when \(A\in K\). On that disk the normalized log \(\log [F_0(-A+w)/F_0(-A)]\) is analytic. Its real part is bounded above by \(Ck\) on a slightly smaller fixed disk: conditional on a real tilted path the \(\le2k\) hold means are at most one, so the positive exponential moment has the elementary product majorant. Cauchy–Carathéodory bounds and the reality of the first coefficient imply \(|\varphi_0(t)|\ge e^{-C k t^2}\) for all sufficiently small real \(t\). In (11) choose \(|t|\le c_1\sqrt{\log(k+1)/k}\) with \(C c_1^2<\min(c',1/2)/2\); the right side is then strictly below this lower bound at all sufficiently large ranks. The qualitative statement follows by taking any fixed \(|t|\le T/\sqrt k\). For the polynomial statement finitely many small ranks and integer dimensions can be included by shrinking \(c_1\), using continuity and positivity at the real centers over compact \(K\). Multiplication by the positive real tilted normalizer proves (1).

## Allowing both positive surpluses to grow

In the quantitative theorem one can replace \(g\le G\) by
\[
                  g\le c_0\log(k+1),\qquad h\le k^{1-\epsilon} ,
\]
for a sufficiently small constant \(c_0=c_0(K,\epsilon)>0\); the width in (1) is unchanged apart from its constant. The path reference \(\mathbb P_h\), all its cutoff and Wasserstein estimates, and the saturated denominator are independent of \(g\).

First, with \(D_* =\sum_iD_i/i\), the proof of the geometric death bound above gives absolute-to-\(K\) constants \(c_2,C_2\) such that
\[
       \mathbb E_h e^{\theta D_*}\le e^{C_2\theta},\qquad
                   1\le\theta\le c_2\log(k+1). \tag{12}
\]
For \(i\le\sqrt{k}\), use \(e^{\theta/i}-1\le(\theta/i)e^\theta\) and \(\sum_{i\le\sqrt{k}} d_i/i\le C k^{-(1-\max K)/2}\). Choose \(c_2<(1-\max K)/4\); the sum of \(d_i(e^{\theta/i}-1)\) here is \(o(\theta)\), and each such term is \(o(1)\). For \(\sqrt k<i\le k/2\), the same sum is at most \(C\theta\sum_i d_i/i\), and the largest term is \(O(\theta/\sqrt k)\). Taking the conditional geometric moment as before and adding the deterministic terminal bound \(2\theta\) proves (12), after adjusting constants for finite ranks.

The pathwise logarithmic error satisfies \(|L_g|\le C_K g D_*\) with an absolute-to-\(K\) constant for all \(g\ge1\): \(|\log R_{iq}|\le g/i\) and its derivative in \(b\) is at most \(C_K g/i\). The same linear factor \(g\) multiplies the early and late truncation errors. The quadratic Taylor error on the bulk is at most \(C g^2/(kd^2)\), since the Taylor remainder for \(\log(1+x)\) at nonnegative \(x\) is bounded by \(x^2/2\). The other bulk errors acquire only a factor \(g\). Thus the same deterministic \(s_k\) has
\[
     \mathbb E_h|L_g-s_k|\le C(g+g^2)k^{-c},\qquad |s_k|\le Cg,
\]
with \(c>0\) independent of \(g\). By (12), \(\mathbb E e^{2|L_g|}\le e^{C'g}\) as long as \(c_0\) is small enough, and \(\mathbb E e^{L_g}\ge e^{-C'g}\) by Jensen. Markov on \(|L_g-s_k|>k^{-c/3}\), Cauchy–Schwarz, then these exponential upper and lower bounds give total variation \(O(k^{-c''})\) with \(c''>0\) after decreasing \(c_0\) once more. The coupled cost error in (11) grows only to \(C g(1+\log k)\). Its product with the proposed width is still \(O(k^{-1/2}(1+\log k)^{5/2})\), yielding (1) as before.

## Universal bounded-surplus moments and the real cutoff law

For fixed \(A\in K\) and \(n=k+h\) with \(h=o(k)\), write \(F_g=F_{k,k+g,n}(-An)\) and
\[
 D_{g,k}=\prod_{i=1}^k(i+g)/(i+\lambda g),\qquad
 U_{k,h}=F_1/(F_0 D_{1,k}).
\]
The scale \(U_{k,h}\) is bounded above and away from zero by the real path comparison. For every fixed nonnegative integer \(g\),
\[
                       \frac{F_g}{F_0 D_{g,k} U_{k,h}^{,g}}\longrightarrow1. \tag{13}
\]
Indeed the deterministic approximation \(s_{k,d}\) is linear in \(g\) up to \(O_g(1/(kd^2))\): the integral term is exactly linear, and the deterministic summands on the support of \(\psi\) have this total Taylor error after the summation. The endpoint bounds permit first fixed \(d\), then \(d\downarrow0\); alternatively choose a common slowly shrinking \(d\) for the finitely many fixed values in question. The exponential moments of the log corrections turn their convergence in probability into convergence of the scalar ratios, giving (13) after comparison with its \(g=1\) case. Also \(U_{k,h}/U_{k,0}\to1\): at any fixed bulk cutoff the same mean square death measure \(M_k\) is used, the only differing parameter of the smooth bulk function is \(n/k\to1\), and its derivatives converge uniformly there. The endpoint errors tend to zero after the bulk cutoff is sent to zero. Consequently the two near-square shape corrections factor asymptotically relative to the two single-surplus corrections at the corresponding normalized price.

Let \(T\) be the physical replacement threshold on the saturated \(k\)-by-\(n\) board (the sum over columns of the cost losses on removing one matching edge as specified in `added-row-beta-gram.md`). Under its genuine tilt \(e^{-An C}\),
\[
       \frac{e^{-T}}{\mathbb E_{-An}e^{-T}}\ \Longrightarrow\
                     \frac{E^\lambda}{\Gamma(1+\lambda)},\qquad E\sim\mathrm{Exp}(1). \tag{14}
\]
In fact the exact added-row formula gives \(\mathbb E_{-An}e^{-gT}=(F_g/F_0)/{k+g\choose g}\). For each fixed positive integer \(g\), use (13) and \(D_{g,k}\sim k^{(1-\lambda)g}\Gamma(1+\lambda g)/\Gamma(1+g)\): the \(g\)-th moment of the left side of (14) tends to \(\Gamma(1+\lambda g)/\Gamma(1+\lambda)^g\). The displayed limiting law has exponential moments at every positive argument since \(0<\lambda<1\), so the moment method gives convergence.

Finally in the global physical cutoff representation *with horizon dimension \(k+g\)*, for each fixed integer \(g\ge1\) and the same near-square other dimension,
\[
     k q\,U_{k,h}^{-1/\lambda}\ \Longrightarrow\ W,\qquad
                                  W\sim\mathrm{Gamma}(\lambda g,1). \tag{15}
\]
Indeed its exact Mellin ratios give \(\mathbb E_g q^{\lambda r}=B(g+r,k)F_{g+r}/[B(g,k) F_g]\). Equations (13) and the gamma product constants give
\[
  \mathbb E_g\!\left[\big((kq)^\lambda/U_{k,h}\big)^r\right] \longrightarrow
                         \frac{\Gamma(\lambda(g+r))}{\Gamma(\lambda g)}
\]
for each fixed positive integer \(r\). This is the moment sequence of \(W^\lambda\), again determinate by its exponential moments. Taking a continuous positive power proves (15). This result supplies the full real distribution of the non-flat interacting cutoff at negative physical tilt; no nonperturbative complex-cutoff estimate follows from the moment statement alone.

## An explicit width throughout the closing-surplus regime

There are constants \(c,c_0>0\) depending only on \(K\) such that for \(B_*=k/(h+1)\ge1\) and \(g\le c_0\log(e B_*)\) the width in (1) can be taken as
\[
                        |t|\le c\sqrt{\log(e B_*)/k}. \tag{16}
\]
For each fixed bound \(G\) the same width holds at all \(g\le G\) with \(c\) also depending on \(G\). In particular it applies to both positive surpluses diverging under the indicated tradeoff. The two orientations can be exchanged if desired.

It suffices to treat \(B_*\to\infty\). On bounded \(B_*\), the established all-board negative variance bound (`ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md`, in unscaled coordinates) already gives a half-width at least \(c_K/\sqrt{k}\) in \(t\) since the real unscaled mark is \(-An\). For large \(B_*\), equation (4) gives \(\Pr(Q>kB_*^{-d})=O_N(B_*^{-N})\) with a sufficiently small positive absolute-to-\(K\) \(d\), by choosing its moment order in terms of \(N\). The unmarked binomial log and the other terms in (8) are at most \(C k\log(eB_*)/B_*+C\log(k+1)+CkB_*^{-d}\). (At \(h=0\) the last bound is unnecessary.) Apply (6) with \(v=B_*^{-\beta}\), choosing \(0<2\beta<\min(d,1/2)\) and \(3\beta<1\). Each comparison cost is negligible versus \(kB_*^{-2\beta}\) uniformly as \(B_*\to\infty\), since \(B_*\le k\). The net entropy \(C B_*^\beta\) is also negligible. This gives the uniform version of (9) with both occurrences of \(k\) in the tolerance and the polynomial tail replaced by \(B_*\).

In the ensuing deterministic-bulk proof take the smoothing cutoff to be \(B_*^{-\beta/100}\). The boundary errors and the bulk update error times \((g+g^2)\) are then \(O((g+g^2) B_*^{-c_3})\). The weighted death estimate (12) still uses \(k\), hence is valid up to \(c_2\log(eB_*)\). Exactly the same normalization and truncation now give path total variation \(O(B_*^{-c_4})\) for \(g\le c_0\log(eB_*)\) with sufficiently small \(c_0\), or for each fixed \(G\) with a different constant. At the proposed width the expected-holding difference cost \(C g(1+\log k)|t|\) is at most \(C(1+\log k)^{5/2}/\sqrt{k}\), hence also \(O(B_*^{-1/3})\). The saturated lower bound is at least \((eB_*)^{-C_K c^2}\), and choosing \(c\) small closes (16).
