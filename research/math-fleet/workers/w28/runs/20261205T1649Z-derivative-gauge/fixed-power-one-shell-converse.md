# Fixed-power one-shell characterization

Let \(R_m=\varphi(m)/m\) for squarefree \(m\), \(p_m=P^+(m)\), and \(T_m=1/|R_m-x|\). Fix a nonattained \(x\in(0,1)\) and \(30/43<t<1\). Let \(F\) be the limiting CDF of the totient ratio. Then \(F'(x)=d\in(0,\infty)\) if and only if, for \(\sigma=\pm1\),
\[
 {H\over\log H}\sum_{\substack{H<T_m\le2H,\ p_m\le T_m^t\\
                    \sigma(R_m-x)>0}}{1\over m}\longrightarrow K,
 \qquad K={e^\gamma t x d\over2}.
\]
The limit is at all real \(H\to\infty\). Use half-open intervals throughout; atomlessness of the full product law handles endpoints. Constants may depend on the fixed cap factor \(c\).

Write \(Y=-\log X=\sum_p B_pw_p\), \(w_p=\log(p/(p-1))\), \(y=-\log x\), and let \(\mu\) be its law. Put \(h=1/H\), \(A=cH^t\) with \(c>0\) fixed, \(\nu_A=\operatorname{law}(\sum_{p\le A}B_pw_p)\), \(U=\sum_{p>H} B_pw_p\), \(\lambda=\nu_A*\operatorname{law}(U)\). Write \(V_0(z)=\prod_{p\le z}(1-1/p)\) and \(v=V_0(H)/V_0(A)\to t\). We have \(\mathbb EU\ll h/\log H\). Denote translation by \(z\) by \(\tau_z\), and put \(a_p=1/(p-1)\), \(\ell=\log(1/t)\). In the convolution algebra of finite signed measures set
\[
 \delta_0+\mathcal R=\prod_{A<p\le H}(\delta_0+a_p\delta_{w_p})^{-1}.
\]
Absolute convergence follows from the geometric series and \(\sum a_p=O_t(1)\). The coefficient on each multiset of \(n\) middle primes is \((-1)^n\prod a_p\) counting multiplicities. Since \(\mu=v\prod(\delta_0+a_p\delta_{w_p})*\lambda\), and the total mass of \(\delta_0+\mathcal R\) equals \(v\), for any constant \(L\) we have
\[
 \eta=v(\lambda-L\,du)-\mathcal R*\eta,\qquad \eta=\mu-L\,du.
 \tag{1}
\]
There is no reciprocal \(v\) on the signed remainder.

### Signed-kernel estimate

Let \(I^\pm_s\) be the two intervals of length \(s\) ending/starting at \(y\), and \(M^*(s)=\sup_{u\ge s,\pm}\mu(I^\pm_u)/u\). With
\[
 k_t=\sum_{n\ge1}{\ell^n\over n!}=e^\ell-1=t^{-1}-1<1,
 \tag{2}
\]
the following two estimates hold:
\[
 \max_\pm |(\mathcal R*\mu)(I_h^\pm)|/h\le(k_t+\varepsilon)M^*(2h)+o(1)
 \tag{3}
\]
for each fixed \(\varepsilon>0\) at all sufficiently small \(h\); if \(M^*\) is bounded then
\[
 \limsup_{h\downarrow0}\max_\pm |(\mathcal R*\eta)(I_h^\pm)|/h
 \le k_t E,\qquad E=\limsup_{s\downarrow0}\max_\pm|\eta(I_s^\pm)|/s .
 \tag{4}
\]
Here \(t>30/43\) supplies the prime theorem; (2) itself needs only \(t>1/2\). At \(t=30/43\) the coefficient is exactly \(13/30\); the prime theorem is used with strict slack.

To prove these estimates, first fix \(n\) and a tuple of distinct, increasing primes. Fix all except the smallest \(p\), put \(S=\sum_{q\ {\rm later}}w_q\), and \(B\) equal to the least later prime, or \(H\) if there is none. Truncate the inner sum at \(B'=\min(B,H^\rho)\) for fixed \(t<\rho<1\). Skip an empty range. We have \(S\le(n-1)w(B')\). On the main range, replacing the prime sum by
\[
 \int_A^{B'} \eta(I_h^\pm-S-w(s)){ds\over(s-1)\log s}
 \tag{5}
\]
costs \(o_{t,\rho,n}(h)(M^*(2h)+|L|)\), uniformly in the later primes and in clipping at either endpoint. Indeed, for a fixed position of the translated measure, the inverse \(p\)-window near \(Q\) has nominal length \(\asymp hQ^2\) and relative length \(o(1)\). The Guth–Maynard short-interval prime number theorem applies with power slack since \(2-1/t>17/30\). For a clipped subinterval the error is still \(o(hQ^2/\log Q)\) in prime count: intervals of length at least a fixed fraction of the nominal width have the uniform theorem, and smaller ones are bounded by a window of that fraction, then let the fraction tend to zero. Partial weighting by \(1/(p-1)\) gives a uniform kernel error \(o(hQ/\log H)\). The sampled measure on this \(Q\)-dyad lies within \(O_n(1/Q)\) of \(y\), and has total variation \(O_n((M^*(2h)+|L|)/Q)\). Summing \(O(\log H)\) dyads proves the assertion. Dyadic endpoints may themselves clip the inverse interval.

Set \(z=w(s)\), \(z_0=w(B')\), \(z_1=w(A)\). The exact positive integration weight is \(g(z)=s(z)/\log s(z)\), decreasing, and \(\int g(z)\,dz=\log(\log B'/\log A)+o(1)\). Let \(G(z)=\eta((y-S-z,y-S])\). Expression (5) integrates \(G(z)-G(z-h)\) or \(G(z+h)-G(z)\) against \(g(z)\). Here \(h=o(z_0)\). For (4), at all nearby endpoints the one-sided signed cumulative bound is at most \((E+\varepsilon)\) times distance from \(y\); hence
\[
 |G(z)|\le(E+\varepsilon)(z+2S)
\]
on \([z_0-h,z_1+h]\). For (3) use \(\eta=\mu\) and \(M^*(2h)\) instead; if \(S<2h\), monotonicity alone gives the same upper bound from the endpoint \(S+z\ge2h\). In both cases endpoints of a test interval can be chosen uniformly because all nonzero sampled distances are \(O_n(H^{-t})\). Translating one integral by \(h\), the boundary terms are \(O_n(h(M^*(2h)+|L|)/\log H)\), since \(z_i g(z_i)=O(1/\log H)\). The interior absolute-weight integral is bounded by
\[
 (1+o(1))h\int_{z_0}^{z_1}z|g'(z)|\,dz+O(h/\log H)
 =h\{\log(\log B'/\log A)+o(1)\}.
\]
The first inequality follows by integrating \(|g(z+h)-g(z)|\) and \(h/z_0=o(1)\). Integration by parts gives the identity on the right. A range shorter than \(h\) contributes only the stated boundary error. The translation term in the interior costs only \(O_n(h/\log H)\) times the cumulative bound: \(2S\int_{z_0}^{z_1}|g'|\,dz\le2Sg(z_0)\le2(n-1)z_0g(z_0)=O_n(1/\log H)\). The same estimate holds at shifted endpoints since \(h=o(z_0)\). Consequently the leading multiplier is exactly the inner prime intensity. Uniform Mertens estimates replace this intensity by \(\sum_{A<p<B'} a_p+o(1)\), uniformly even for \(B'\) close to \(A\). Summing over ordered later primes bounds the leading coefficient by \(\ell^n/n!+o(1)\). The use of the simplex of ordered distinct primes supplies the factorial.

For the omitted upper strip, repeats, and summable tail, the following cruder bound suffices. Let \(j\) be the multiplicity of the smallest \(p\) among \(n\le N=\lceil4\log H/\log2\rceil\) marks. Replace \(a_p^j\) by \(a_p(\max a_p)^{j-1}\). On a dyad \(p\asymp Q\) below \(H/8\), the inverse window for \(jw_p\) has nominal length \(\asymp hQ^2/j\gg Q^{\delta_t}\), and length at most a fixed fraction of \(Q\). Brun–Titchmarsh bounds the kernel by \(C_t hQ/(j\log H)\), including clipped endpoints by the nominal-width bound. Sampled measure has mass at most \(C n(M^*(2h)+|L|)/Q\) from \(|S+jw_p|\le Cn/Q\). Thus each dyad costs at most \(C_t n h(M^*(2h)+|L|)/\log H\) before the repeated-prime factor. The range \(p>H/8\) gives this bound directly from \(\sum_{H/8<p\le H}a_p\ll1/\log H\) and displacement \(O(nh)\). Hence the absolute bound over the entire inner range is \(C_t n h(M^*(2h)+|L|)\); restricting to \(p>H^\rho\) saves a factor \(O(1-\rho+1/\log H)\). For each fixed \(n\), the upper strip disappears as \(\rho\uparrow1\). Repeats of the smallest prime carry \(\max a_p=o(1)\), and repeats among a fixed number of later primes carry \(\sum a_p^2=o(1)\).

Let \(b_k\) be the total absolute weight of the middle multisets of size \(k\). Then \(\sum 2^k b_k=\prod(1-2a_p)^{-1}=O_t(1)\). For \(J<n\le N\) the dyadic bound above, summed over the multiplicity and later primes, costs \(O_t(2^{-J/2})h(M^*(2h)+|L|)\), by summing \(n\sum_{j=1}^n(\max a_p)^{j-1}b_{n-j}\) against the geometric tail. For \(n>N\) the total raw weight is \(O_t(2^{-N})=O(h^4)\), and \(|\eta|\) on any translated \(h\)-interval is at most \(1+|L|h\). First choose \(J\) large, then \(\rho\) close to one, then \(H\) large. This proves (3)–(4). When \(E=0\), the same proof gives \(o(h)\) for any fixed bounded translated \(h\)-window: its length is a fixed multiple of \(h\), and the changes to \(G\)'s arguments are \(O(h)\).

### Applying the self cutoff

Assume the two shell limits are \(K>0\). A dyadic telescope gives \(\sum_{T_m>Z,\,p_m\le T_m^t,\,\sigma(R_m-x)>0}1/m\sim 2K\log Z/Z\), since the relative error is uniform over all starts \(Z'\ge Z\). Thus on each fixed signed ratio window \(x+h[u,v]\), including a half-window with endpoint zero, the self sum of \(1/m\) is \((2K(v-u)+o(1))h\log H\); windows crossing zero follow by addition. Squeezing nearby endpoints handles strictness. On the corresponding log-side window \(y+hJ\), the spatial factor is \(x\), and dividing by \(R_m=x+O(h)\) converts \(1/m\) to \(1/\varphi(m)\). The resulting self raw sum is \((2K|J|+o(1))h\log H\). Write \(L=2Ke^{-\gamma}/t\), so \(V_0(cH^t)\) times that sum is \((L|J|+o(1))h\).

For an upper bound on the deterministic prefix mass on a bounded window \(J\), choose \(c>0\) sufficiently small that \(A\le\min_{Y_m\in y+hJ}T_m^t\). Every deterministic prefix there is self-admissible, giving the upper bound. For a lower bound first take \(J\) a positive distance from zero and choose \(c\) sufficiently large that \(A\ge\max_{Y_m\in y+hJ}T_m^t\). Each self-admissible support there is a deterministic prefix. Each individual sandwich is valid because (1) and the operator estimate hold at every fixed \(c\); no equality for a single predetermined \(c\) is assumed.

Passing through the post-\(H\) tail costs only \(o(h)(1+M^*(2h))\) outside the expanded/contracted window. Indeed an independent copy of the complete post-\(A\) tail is \(\le h\) with probability bounded below by \(v\Pr(U\le h)\gg_t1\) by suppressing the middle band. Thus \(\nu_A(B(y,Ch+u))\ll_t (Ch+h+u) M^*(2h)\) with \(C\ge1\); the factor two for two signs is harmless here. Integrate on \(U>\varepsilon h\), using \(\mathbb EU+h\Pr(U>\varepsilon h)=o(h)\) for each fixed \(\varepsilon>0\). For \(U\le\varepsilon h\) expand or contract by \(\varepsilon h\); on a lower bound the good-tail probability tends to one.

First use an upper self sandwich for each expanded half-window, (1) with \(L=0\), and (3). This gives \(\max_\pm\mu(I_h^\pm)/h\le C+(k_t+\varepsilon+o(1))M^*(2h)\). Choose the coefficient below one and induct on decreasing dyadic intervals to bound \(M^*\). Next use (1) with the stated \(L\) and (4). For the upper limit choose the small cap for the expanded half-window; for the lower limit use a contracted interval inside the half-window a distance \(\varepsilon h\) from both endpoints, so the large cap is finite. The resulting inequalities yield
\[
 E\le k_t E+O_t(\varepsilon L).
\]
Take \(\varepsilon\downarrow0\) to get \(E=0\). This proves the full derivative \(L\) in log space and \(d=L/x\) in ratio space.

Conversely, under \(F'(x)=d\) the log law has \(L=xd\), \(M^*\) bounded and \(E=0\). The translated-window form of (4) in (1) gives \(\lambda(y+hJ)=L|J|h+o(h)\) for each fixed interval and every fixed cap \(cH^t\), since \(v\to t>0\). The preceding post-tail bound and expanded/contracted windows transfer this to \(\nu_A\). On a ratio shell \(H<T_m\le2H\) the self raw sum is sandwiched between the deterministic cutoffs \(H^t,(2H)^t\); each gives the stated \(K=e^\gamma t x d/2\), using \(1/m=R_m/\varphi(m)\). This proves necessity.

The short-interval input is Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Ann. of Math. 203 (2026), 623–675, DOI 10.4007/annals.2026.203.2.6. The other prime inputs are Mertens and Brun–Titchmarsh.
