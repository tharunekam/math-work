# A lower-tail law for genuine terminal mass averaged over the centre

Let $R_m=\phi(m)/m$, $T=1/(R_m-x)$ for $R_m>x$, $P^+(m)\le T$ be the genuine squarefree terminal condition, and $d(m)=\operatorname{odd}(\phi(m))$. Write $\sigma_{-1}(n)=\sum_{b\mid n}1/b$, $\log_i$ for the $i$-fold iterated natural logarithm, and $c_o=e^\gamma/2$. Let $J$ be a nonempty open interval with closure in $(0,1)$. Fix a nonnegative integer $j$ and $0<\lambda<1$. Then, as $L\to\infty$,
$$
 \int_J
 \sum_{\substack{e^L<T\le e^{2L},\ P^+(m)\le T\\ m\ {\rm squarefree}\\
 \sigma_{-1}(d(m))\le\lambda c_o\log_3T}}
 V_j(m)\,dx=L^{\lambda-1+o(1)} .
 \tag{1}
$$
There is no rank restriction. The weight is the actual positive moment $V_j(m)=T(\log m/\log T)^j/[m(\log T)^2]$. The upper remains valid if only the small-prime part $d(m)_{\le\log_2T}$ satisfies the displayed divisor-sum condition. In particular, for any fixed $K$, or uniformly for any envelope $K(T)=o(\log_3T)$, the corresponding left side is $O_\varepsilon(L^{-1+\varepsilon})$ for every $\varepsilon>0$. Lebesgue-almost everywhere these genuine subfamilies have finite total mass over all sufficiently large times.

The logarithmic size of an exceptional set can be quantified. If $\nu$ is a finite Borel measure on $J$ with $\nu(I)\le C|I|(1+\log(1/|I|))^\alpha$ for small intervals, $\alpha\ge0$, the upper in (1) becomes $L^{\lambda+\alpha-1+o(1)}$. Thus the set of centres with infinite restricted mass has zero Hausdorff measure for the gauge $h_\alpha(r)=r(1+\log(1/r))^\alpha$ when $\alpha<1-\lambda$. For $K(T)=o(\log_3T)$ the assertion holds for every $\alpha<1$. This conclusion is about sizes of sets of centres. The arithmetic estimates below are uniform in the squarefree labels, without a density hypothesis on $x$.

## The reciprocal pool

Set $Y\to\infty$, $H=\log_2Y$, and
$$
 A_\lambda(Y)=\sum_{\substack{m\ {\rm squarefree},\ P^+(m)\le Y\\
              \sigma_{-1}(d(m))\le\lambda c_o\log H}}
              {1\over\phi(m)} .
$$
Then
$$
 A_\lambda(Y)=(\log Y)^{\lambda+o(1)}.
 \tag{2}
$$
The upper permits $\sigma_{-1}(d(m)_{\le H})$ in the restriction and a factor $\exp(b\log m/\log Y)$ in the summand, for each fixed $b>0$. Both statements allow a threshold $(\lambda+o(1))c_o\log H$.

To prove the upper put $A=\max(1,\lfloor\sqrt{\log H}\rfloor)$. Classify odd primes $\ell\le H$ by the deficient set $D=\{\ell:v_\ell(\phi(m))<A\}$. Delete every prime $p\mid m$ congruent to $1\bmod\ell$ for any $\ell\in D$. There are at most $A\pi(H)=o(H)$ deleted primes, since each such $p$ contributes to one of the deficient valuations in the exact product $\phi(m)=\prod_{p\mid m}(p-1)$. No bound on the total rank is used. For $w_p=p^{b/\log Y}/(p-1)$, $\sum_{p\le Y} w_p=H+O_b(1)$ by Mertens and $\sum_{p\le Y}\log p/p\ll\log Y$. Summing over all sets of at most $r=A\pi(H)=o(H)$ deleted primes has cost at most
$$
 \sum_{k=0}^{r}\frac{(H+O_b(1))^k}{k!}=\exp(o(H)).
$$
The number of profiles is $2^{\pi(H)}=\exp(o(H))$.

For fixed $D$ the undeleted primes must avoid $1\bmod\ell$ for all $\ell\in D$. The proportion of allowed reduced classes modulo $Q=\prod_{\ell\in D}\ell$ is
$$
 \rho(D)=\prod_{\ell\in D}(1-1/(\ell-1))
 \le \left(\prod_{\ell\in D}\sum_{v=0}^A\ell^{-v}\right)^{-1}
 \le {\sigma_{-1}(d(m)_{\le H})\over
              \prod_{3\le\ell\le H}\sum_{v=0}^A\ell^{-v}}
 \le \lambda+o(1).
$$
Products over $\ell$ here and below are over primes. The second inequality uses the nondeficient valuations. The full denominator is $(c_o+o(1))\log H$ by Mertens' product theorem; the finite truncation multiplies it by $\prod_{\ell\ge3,\ell\le H}(1-\ell^{-A-1})=1+o(1)$.

For clarity the harmonic prime bound is uniform in this growing modulus. Fix $\eta>0$, put $P_0=\exp((\log Y)^\eta)$, and use the trivial $ \sum_{p\le P_0}1/p=\eta H+O(1)$. Chebyshev gives $Q\le \exp(C H)$. For $z\ge P_0$, $Q\le(\log z)^{C/\eta}$. Classical Siegel–Walfisz, summed over at most $Q$ reduced classes with logarithmic saving exponent larger than $C/\eta+3$, gives
$$
 \pi_{\rm allowed}(z)=\rho(D)\operatorname{Li}(z)+O_\eta(z/\log^2 z)
$$
uniformly there (the possible primes dividing $Q$ below $P_0$ cause a harmless bounded-by-$Q$ term). Partial summation over $P_0<p\le Y$ gives $\rho(D)(1-\eta)H+O_\eta(1)$. Replacing $1/p$ by $w_p$ costs $O_b(1)$ across all primes. The undeleted Euler product is therefore at most $\exp((\lambda+\eta+o(1))H)$. Multiply by the deleted/profile costs and let $\eta$ decrease. This proves the upper in (2), also for $\lambda=0$ understood as a threshold $o(\log H)$.

## Matching lower exponent

Here it is useful to allow a prescribed squarefree seed $B$, an interval containing $R_B$, and a fixed lower bound on the sizes of added primes. For arbitrary small $\delta>0$ choose a finite set $F$ of sufficiently large odd primes, all larger than the prime divisors of $B\phi(B)$, such that
$$
  \lambda-\delta<\rho_F:=\prod_{\ell\in F}(1-1/(\ell-1))
    \le d_F:=\prod_{\ell\in F}(1-1/\ell)<\lambda .
$$
Indeed, starting above an arbitrarily large cutoff, multiply consecutive Euler factors until the product falls just below a value strictly between $\lambda-\delta/2$ and $\lambda$; the final overshoot tends to zero with the cutoff, as does $|\log(\rho_F/d_F)|\ll\sum_{\ell>\mathrm{cutoff}}\ell^{-2}$. The products can thus be kept a fixed positive distance below $\lambda$.

Allow as new prime factors only $P_1<p\le Y$ that avoid $1\bmod\ell$ for every $\ell\in F$, with $P_1$ fixed larger than every seed prime. The total reciprocal weight of all squarefree $m=B n$ so obtained is $(\log Y)^{\rho_F+o(1)}$ by the prime number theorem in a fixed progression and the Euler product. After normalization the choices of the new primes are independent, with inclusion probability exactly $1/p$. Since no $\ell\in F$ divides $\phi(m)$,
$$
 \sigma_{-1}(d(m)_{\le H})
 \le \prod_{\substack{3\le\ell\le H\\\ell\notin F}}(1-1/\ell)^{-1}
 =(d_F+o(1))c_o\log H .
$$
The remaining odd factors cost $1+o(1)$ in probability. Indeed, for $H$ exceeding the prime divisors of the seed totient, their expected reciprocal sum is at most
$$
 \sum_{\ell>H}{1\over\ell}
       \sum_{\substack{p\le Y\\p=1\bmod\ell}}{1\over p}
 \ll {1\over H}+{\log_2Y\over H\log H}=o(1).
$$
For $p\le\ell^2$ bound the inner sum by $O(\log\ell/\ell)$ over all integers $1+k\ell$; summing uses $\sum_{\ell>H}\log\ell/\ell^2\ll1/H$. For $p>\ell^2$, Brun–Titchmarsh gives $\pi(z;\ell,1)\ll z/(\ell\log z)$ for $z\ge\ell^2$. Partial summation supplies the second bound using $\sum_{\ell>H}\ell^{-2}\ll1/(H\log H)$. Since $\log(1-1/\ell)^{-1}\le 2/\ell$ for $\ell\ge3$, Markov's inequality proves the assertion. A proportion $1-o(1)$ meets the full divisor-sum condition.

The interval and height requirements used below also cost at most a fixed fraction. If $R_B$ lies inside an interval $J'$, choose $P_1$ so large that the expected additional logarithmic Euler loss, at most $\sum_{p>P_1}[-\log(1-1/p)]/p$, is smaller than any prescribed multiple of the available logarithmic margin. The probability of at least one selected prime in $(\sqrt Y,Y]$ tends to $1-2^{-\rho_F}>0$, by Mertens in the fixed allowed classes. Choose the margin failure probability below half this limit. The intersection with $R_m\in J'$, $\log m\ge\tfrac12\log Y$ and the full divisor bound has positive probability by the union bound. Letting $\delta$ decrease proves (2) with these added restrictions, whenever a seed inside $J'$ is chosen.

## Passing to the actual terminal weights

On $e^L<T\le e^{2L}$ the defining weight satisfies, on $x\in J$,
$$
 V_j(m)\ll_J {T\over\phi(m)L^2}(1+\log m/L)^j .
$$
It is also bounded below by a constant times $T/(\phi(m)L^2)$ when $\log m\ge L/2$ on that interval (and in all cases for $j=0$). Here $R_m\ge\inf J$ compares $m$ to $\phi(m)$. On this shelf $H=\log_2(e^{2L})=\log(2L)$, while $\log_3 T=\log\log L+o(1)$. For the small-prime-part version of the upper use $H'=\log L$ in the proof of (2), uniformly equivalent and at most every $\log_2 T$ on the shelf.

Drop the time constraint only in the arithmetic pool and allow all $P^+(m)\le e^{2L}$. For a fixed $m$, integrating the bound on an ordinary time dyad $u<T\le2u$ costs $O_{\nu,J}(L^{\alpha-2}(1+\log m/L)^j/\phi(m))$, since the allowed $x$ form an interval of length $O(1/u)$. The $O(L)$ such dyads give $O(L^{\alpha-1})$ times the normalized arithmetic weight. The exponential height allowance in (2) absorbs the fixed polynomial. This gives the claimed upper. Summation on $L=2^n$ gives finite integral of the nonnegative total if $\alpha<1-\lambda$. The divergence set is Borel; the Frostman lemma for the increasing doubling gauge $h_\alpha$ on small intervals (applied to compact subsets in the usual capacitability formulation) gives its stated Hausdorff nullity.

For the lower choose an interval $J'$ with closure inside $J$, and a seed $R_B\in J'$ by density of the finite Euler products. Apply the lower in (2) with $Y=e^L$, inside $J'$ and with $\log m\ge L/2$. The strict deficit $d_F<\lambda$ absorbs the small threshold changes across the shelf. For every such $m$ the full interval $x=R_m-1/t$, $e^L<t\le e^{2L}$, lies in $J$ for large $L$, and $P^+(m)\le e^L<t$. Its integral is at least
$$
 {c_{J,j}\over\phi(m)L^2}\int_{e^L}^{e^{2L}}{dt\over t}
 ={c_{J,j}\over\phi(m)L}.
$$
Combine with the arithmetic lower and let $\delta$ decrease to prove (1).


## One large witness and a genuinely deep last offset

For any fixed $D>0$ and $\eta>0$, (1) retains its exact exponent after requiring simultaneously $0<p-Q_{m/p}\le p^{-D}$ and $P^+(m/p)<p^\eta$, where $p=P^+(m)$ and $Q_n=R_n/(R_n-x)$. The terminal time can also be bounded by a fixed power of $p$. Indeed choose $0<a<b<c<1/(D+2)$ with $a<b\eta$. In the lower argument allow earlier added primes only up to $Y^a$ and take exactly one last prime $p\in(Y^b,Y^c]$ avoiding $1\bmod\ell$ for $\ell\in F$, with $Y=e^L$. The former pool still has mass $(\log Y)^{\rho_F+o(1)}$; the latter independent mark has harmonic mass tending to $\rho_F\log(c/b)>0$. For this single mark weighted by $1/(p-1)$ and normalized, the expected sum of reciprocals of prime divisors of $p-1$ above $H=\log_2Y$ is $o(1)$ by the same unrestricted double sum used for (2), divided by its positive total mass. The old small-prime saturation bound still holds across both factors. The expected additional Euler loss from the last prime is $o(1)$, so the seed interval and full divisor restriction again retain a fixed positive proportion. Now $\log m\ge bL$ supplies the lower moment bound in place of $L/2$. For all $t$ on the full shelf the exact identity
$
 p-Q_{m/p}={p\over1+R_m t/(p-1)}
$
gives the stated positive depth because $R_m$ stays bounded below, $t\ge Y$ and $(D+2)c<1$. Also $P^+(m/p)\le Y^a<p^\eta$ and $t\le Y^2\le p^{2/b}$. All terminal labels remain uniquely indexed by the last prime. The general upper of (1) applies without change.

The proof uses Mertens' and Siegel–Walfisz's theorems in their classical forms, and the interval Brun–Titchmarsh inequality of H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134. The ordinary natural-density normal order of $\sigma(\phi(n))/\phi(n)$ goes back to L. Alaoglu and P. Erdős, *A conjecture in elementary number theory*, Bull. Amer. Math. Soc. **50** (1944), 881–882. For related iterates see P. Erdős, A. Granville, C. Pomerance and C. Spiro, *On the normal behavior of the iterates of some arithmetic functions*, especially Theorem 4.2 for $\phi(n)/\phi_2(n)$. The present leading exponent concerns the reciprocal squarefree pool and the genuine terminal moments integrated over their original centre, including their lower-tail deviation. The proof above gives that exponent directly. The exceptional set can still contain individual centres of interest to the derivative question.
