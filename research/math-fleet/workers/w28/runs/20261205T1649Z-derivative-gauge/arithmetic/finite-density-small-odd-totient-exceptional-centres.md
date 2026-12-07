# A small-totient sector at centres of finite upper density

Write $R_m=\phi(m)/m$, $T=1/(R_m-x)$ for $R_m>x$, $P^+(m)\le T$ and $V_j(m)=T(\log m/\log T)^j/[m(\log T)^2]$ for genuine squarefree labels. Set $d(m)=\operatorname{odd}\phi(m)$, $\sigma_{-1}(d)=\sum_{e\mid d}1/e$, and $a=1/\log2$. Fix $j\ge0$, $K<\infty$ and $0\le\beta<1$. On the set of $0<x<1$ where Schoenberg's law has finite upper symmetric density, the subset on which the total $V_j$ of labels satisfying
$$
 \sigma_{-1}(d(m))\le K(\log_3T)^\beta
 \tag{1}
$$
diverges has zero Hausdorff measure for each gauge
$$
 g_c(r)=r\exp\{c\,\log_2(1/r)\log_4(1/r)\},\qquad
       0\le c<a(1-\beta).
 \tag{2}
$$
Logs are iterated natural logs at large arguments. There is no restriction on the rank, height or last-prime offset. For $\beta=0$ this gives a stronger exceptional-set estimate than each fixed gauge $r(\log(1/r))^C$.

The geometric input is the prior finite-upper-density rank separation of [prime-intensity-tilt.md](../prime-intensity-tilt.md): at each such $x$, for a constant $B_x<\infty$ and every finite squarefree $m$, $|R_m-x|\ge\exp(-B_x2^{\omega(m)})$. Its proof starts from $|R_m-x|\gg_x1/(m\log(2m))$ by prescribing a finite Euler cylinder, and grows sorted prime blocks by the remaining Euler loss. We apply the result at its finite-upper-density hypothesis. Decompose the centres into countably many strata where $B_x\le B$ and $x$ lies in a fixed compact subinterval of $(0,1)$. All actual records with $e^L<T\le e^{2L}$ on that stratum have
$$
 \omega(m)\ge a\log L-O_B(1).
 \tag{3}
$$

## The arithmetic upper

Let $Y=e^{2L}$, $H=\log_2Y$ and $z=H/\log H$. It suffices for the arithmetic upper to assume $\sigma_{-1}(d(m)_{\le z})\le K'(\log H)^\beta$, where $d_{\le z}$ is the part supported on primes $\le z$. We prove that all $P^+(m)\le Y$ with this condition and $\omega(m)\ge aH-O_B(1)$ have total $e^{b\log m/\log Y}/\phi(m)$ weight at most
$$
 \exp\{-a(1-\beta)H\log\log H+O_{K',B,b}(H)\}
 \tag{4}
$$
for each fixed $b\ge0$. In fact any fixed positive rank coefficient can replace $a$ in the arithmetic statement.

Take $s=(\log H)^{1-\beta}$. Classify the profiles by the set $D$ of odd primes $\ell\le z$ missing from $\phi(m)$; there are at most $2^{\pi(z)}=\exp(o(H))$ profiles. Every prime of $m$ must avoid $1\bmod\ell$ for $\ell\in D$. The allowed fraction of reduced residue classes modulo $Q=\prod_{\ell\in D}\ell$ is
$$
 \rho=\prod_{\ell\in D}(1-1/(\ell-1))
 \le {\prod_{\ell\mid d,\ 3\le\ell\le z}(1+1/\ell)
        \over\prod_{3\le\ell\le z}(1+1/\ell)}
 \ll K'(\log H)^{\beta-1}.
$$
Here $(1-1/(\ell-1))(1+1/\ell)<1$, and Mertens evaluates the full denominator up to fixed constants. Set $P_0=\exp(\exp(H/\log H))$. The interval of primes below $P_0$ costs at most $H/\log H+O(1)$ in reciprocal sum. Chebyshev gives $Q\le e^{C H/\log H}\le(\log P_0)^C$. Thus on every $y\ge P_0$ Siegel–Walfisz applies with a fixed logarithmic modulus exponent, uniformly in all profiles. Sum over all allowed classes with an error-saving exponent larger than $C+3$ and use partial summation as in the lower-tail companion. This gives an upper $O(1)+\rho H$ for the reciprocal sum between $P_0$ and $Y$. Allowing $p^{b/\log Y}/(p-1)$ instead of $1/p$ costs $O_b(1)$ over all primes. It follows that the Euler product in one profile weighted by $s^{\omega(m)} e^{b\log m/\log Y}/\phi(m)$ is at most $\exp(O_{b,K'}(H))$. The argument uses $s H/\log H\le H$ and $s\rho H=O_{K'}(H)$. Divide by $s^{aH-O_B(1)}$ and sum profiles to get (4).

On $e^L<T\le e^{2L}$ we have $\log_3T=\log H+o(1)$ and (3) is the rank bound in (4). If a finite measure $\nu$ is supported on a stratum and satisfies $\nu(I)\ll g_c(|I|)$, each ordinary dyadic time interval $u<T\le2u$ costs at most
$$
 O_j(L^{-2})\exp\{cH\log\log H+O_c(H)\}
 (1+\log m/L)^j/\phi(m)
$$
after integrating its actual term against $\nu$. Indeed the possible $x$ lie in an interval of length $O(1/u)$. There are $O(L)$ dyads, and the polynomial height is absorbed by (4). The complete integrated shelf is consequently at most
$$
 \exp\{-[a(1-\beta)-c]H\log\log H+O_{B,K,c,j}(H)\}.
$$
This is summable over $L=2^n$ whenever $c<a(1-\beta)$. The stratum defined by the fixed global rank-gap constant can be taken closed (intersection of the countably many closed inequalities); the divergence set is Borel. The Frostman lemma for the continuous doubling gauge near zero in (2), or its compact-subset formulation, gives Hausdorff nullity. The countable stratum union proves the claim.

## Sharp arithmetic cost before imposing the location

The coefficient in (4) is sharp in the reciprocal pool if the full divisor condition is imposed, for every rank coefficient $a>0$. For $\beta=0$ assume the fixed bound $K>1$; for $\beta>0$ let $K$ be any positive constant. Write $U=H^2$. For $\beta=0$ forbid all odd primes $\ell\le U$ from dividing $\phi(m)$. For $\beta>0$ choose $h$ with $\log h=\eta(\log H)^\beta$, $\eta>0$ fixed sufficiently small, and forbid the odd primes $h<\ell\le U$. For admitted primes $p$, none of these $\ell$ may divide $p-1$. Admit only $P_0<p\le Y$. Their harmonic sum is
$$
 M=(1+o(1)) H \prod_{\ell\ \mathrm{forbidden}}(1-1/(\ell-1))
   \asymp H/(\log H)^{1-\beta}.
$$
For the asserted equivalent, apply even and odd Bonferroni with orders $k,k+1$ above $20\sum_{\ell\le U}1/(\ell-1)+O(1)$. Moduli are $\le U^{k+1}=\exp(O(\log H\log\log H))\le\log P_0$. The independent truncation error is at most $(\sum1/(\ell-1))^{k}/k!=O((\log U)^{-3})$, negligible relative to the allowed product, which is $\gg1/\log U$ by Mertens. Siegel–Walfisz with fixed exponents and partial summation is uniform: for a modulus $d$ in this range the harmonic AP sum from $P_0$ to $Y$ is $(H-H/\log H)/\phi(d)$ with an absolute error $O((\log P_0)^{-2})$; the number of terms is at most $O(U^{k+1})$, so their total error is negligible. Removing the factor at 2 in these products is understood.

On admitted primes use independent odds $s'/(p-1)$, $s'=(aH+H^{3/4})/M\asymp(\log H)^{1-\beta}$. The mean number of marks is $aH+H^{3/4}+o(1)$, since all $p>P_0$; its variance is at most the mean. Thus with probability $1-o(1)$ the rank lies between $aH$ and $aH+2H^{3/4}$. The expected sum of reciprocals of large prime divisors $\ell>U$ of $\phi(m)$ is at most
$$
 O(s')\sum_{\ell>U}{1\over\ell}
        \sum_{\substack{p\le Y\\p=1\bmod\ell}}{1\over p}
 \ll s'(1/U+H/(U\log U))=o(1)
$$
by the elementary/Brun–Titchmarsh split at $\ell^2$ from the lower-tail companion. The part on the admitted small $\ell$ is 1 for $\beta=0$ or is bounded by $(e^\gamma/2+o(1))\log h$ for $\beta>0$. The forbidden primes contribute no factor. By choosing $\eta$ small, Markov's inequality implies that the required full $\sigma_{-1}(d(m))$ bound holds with probability $1-o(1)$. Undo the odds change on that simultaneous event: the reciprocal mass is at least $(1-o(1))(s')^{-aH-2H^{3/4}}$, since the normalizing Euler product is at least one. This matches the leading $H\log\log H$ exponent in (4). This lower bound imposes the arithmetic rank and divisor conditions. It does not assert existence of a finite-density centre at which those labels carry divergent mass.
