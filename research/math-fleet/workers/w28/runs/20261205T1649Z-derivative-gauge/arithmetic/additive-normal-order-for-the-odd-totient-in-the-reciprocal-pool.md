# An additive normal order at the critical odd-totient threshold

For $t\to\infty$ put $H=\log\log t$, $c_o=e^\gamma/2$. On all squarefree $m$ with $P^+(m)\le t$ use either normalized reciprocal mass $1/m$ or normalized mass $1/\phi(m)$. For both these measures,
$$
 \sigma_{-1}(\operatorname{odd}\phi(m))-
              c_o(\log H+\gamma)\longrightarrow0
 \quad\hbox{in probability}.                                      \tag{1}
$$
This is additive precision. For genuine $V_j$ integrated over a fixed centre interval on a full logarithmic time shelf, the mass outside each fixed positive additive tolerance tends to zero. The accompanying prime-process note proves this last transfer and its denominator.

Alaoglu and Erdős, *A conjecture in elementary number theory*, Bull. Amer. Math. Soc. **50** (1944), 881–882, discussed the ordinary density-one leading normal order of $\sigma(\phi(n))/\phi(n)$. Related leading normal orders of iterates appear in Erdős–Granville–Pomerance–Spiro, *On the normal behavior of the iterates of some arithmetic functions*. The proof below concerns the two finite squarefree reciprocal measures and gives the additive centering they require. It uses the classical prime number theorem with its usual remainder, Siegel–Walfisz with fixed logarithmic modulus exponent, and Brun–Titchmarsh.

## Prime occupancy with uniform errors

Under the two measures the primes $p\le t$ are independent with mark probability $q_p=1/(p+1)$ or $q_p=1/p$, respectively. The assertions below hold for each choice. Define
$$
 v=H/(\log H)^3,\quad z=H(\log H)^3,\quad P_0=\exp(H^8).
$$
For $p>P_0$ and all integers $d\le z^2$ the harmonic prime sum in the class $1\bmod d$ is
$$
 \sum_{P_0<p\le t,\ p=1\bmod d}\frac1p
    ={H-\log_2P_0\over\phi(d)}+O(H^{-12}).              \tag{2}
$$
Indeed $d\le(\log y)^1$ throughout $y\ge P_0$ for large $t$. Take the classical Siegel–Walfisz absolute estimate for $\pi(y;d,1)$ with an error $O(y/\log^4 y)$, then partially sum endpoints and integral; the total error is $O((\log P_0)^{-3})$. The difference replacing $1/p$ by $q_p$ on $p>P_0$ is $O(1/P_0)$. All constants here are independent of the growing $d$. For the small primes we need only the bound
$$
 \sum_{p\le P,\ p=1\bmod d}\frac1p\ll {\log(2d)\over d}
                  +{\log_2(3P)\over\phi(d)}\quad(d\ge2).
 \tag{3}
$$
For $p\le d^2$ sum over $1+kd$, $k\ge1$. For $p>d^2$ use Brun–Titchmarsh $\pi(y;d,1)\ll y/(\phi(d)\log y)$, followed by partial summation.

For every odd $\ell\le v$, the expected number of selected primes $p>P_0$ with $p=1\bmod\ell$ is $\gg H/(\ell-1)\gg(\log H)^3$, by (2). Independent Bernoulli Chernoff bounds and a union bound over $\ell\le v$ show that all these counts exceed $10\log H$ with probability $1-o(1)$. On that event the missing prime-power contribution to $\log\sigma_{-1}(\operatorname{odd}\phi(m))$ from replacing the actual factors at $\ell\le v$ by their saturated Euler factors is $O(H3^{-10\log H})=o(1/\log H)$.

For each prime $\ell$ in $v<\ell\le z$ write $I_\ell=1_{\ell\mid\phi(m)}$. By independence and $\phi(m)=\prod_{p\mid m}(p-1)$,
$$
 \mathbb E I_\ell=1-e^{-H/\ell}+O((\log H)^6/H)
 \tag{4}
$$
uniformly. In fact the missing probability is $\prod_{p=1\bmod\ell}(1-q_p)$ over $p\le t$. By (2),(3) its negative logarithm is $H/(\ell-1)+O(\log H/\ell+H^{-12}+1/\ell^2)$. Here $\sum_{p=1\bmod\ell}1/p^2=O(1/\ell^2)$ bounds both the choice of mark odds and the error of replacing $-\log(1-q_p)$ by $q_p$. Replacing $H/(\ell-1)$ by $H/\ell$ yields (4).

For two distinct such primes $\ell,k$, the joint missing probability equals the product of their separate missing probabilities times $\prod_{p\le t,\ p=1\bmod \ell k}(1-q_p)^{-1}$. By (3) this last product has logarithm $O((\log H)^6/H)$; only the common arithmetic progression creates dependence. Hence $|\operatorname{Cov}(I_\ell,I_k)|\ll(\log H)^6/H$. Since $\sum_{v<\ell\le z}1/\ell=O(1)$ and $\sum_{\ell>v}1/\ell^2=O(1/v)$, the variance of $\sum_{v<\ell\le z}I_\ell/\ell$ is $o((\log H)^{-2})$. Its mean can be replaced by the sum with $I_\ell$ replaced by $1-e^{-H/\ell}$, up to $o(1/\log H)$ by (4). Throughout this range the logarithm of the actual divisor factor is $I_\ell/\ell+O(1/\ell^2)$, regardless of valuations.

Finally the expected harmonic contribution of all primes $\ell>z$ dividing $\phi(m)$ is at most
$$
 \sum_{\ell>z}\frac1\ell\sum_{p\le t,\ p=1\bmod\ell}\frac1p
  \ll 1/z+H/(z\log z)=o(1/\log H)
$$
by (3) and Chebyshev's bounds for prime tails. The logarithms of all such Euler factors are at most twice this nonnegative random harmonic sum before expectation. Markov makes their actual contribution $o_{\mathbb P}(1/\log H)$.

## The transition constant

Put $D_H=\prod_{3\le\ell\le H}(1-1/\ell)^{-1}$. Combining these estimates gives
$$
 \log {\sigma_{-1}(\operatorname{odd}\phi(m))\over D_H}
   = \sum_{\ell\ {\rm odd\ prime}}
       \frac{1-e^{-H/\ell}-1_{\ell\le H}}{\ell}
      +o_{\mathbb P}(1/\log H).                              \tag{5}
$$
Extending the deterministic sum below $v$ costs $O(e^{-(\log H)^3}\log H)$ and above $z$ costs $O(H/(z\log z))$. Also $-\log(1-1/\ell)=1/\ell+O(1/\ell^2)$ above $v$.

For $w(u)=1-e^{-1/u}-1_{u\le1}$, the prime number theorem with partial summation on compact subintervals of $(0,\infty)$ gives
$$
 \log H\sum_\ell w(\ell/H)/\ell \longrightarrow
   \int_0^\infty w(u)\,du/u=\gamma .
$$
The single jump causes no difficulty for Riemann integration. For $\ell>MH$ the absolute sum is $O(1/(M\log H))$. For $\ell<H/M$ split into dyads $H2^{-k-1}<\ell\le H2^{-k}$ down to $\sqrt H$; each has reciprocal mass $O(1/\log H)$ and coefficient at most $e^{-2^k}$. Below $\sqrt H$ the sum is exponentially small. These estimates justify first taking $H\to\infty$ then $M\to\infty$. Substitution $t=1/u$ gives $\int_0^1(1-e^{-t})\,dt/t-\int_1^\infty e^{-t}\,dt/t=\gamma$, the standard integral for Euler's constant (also obtained from the constant term of $\Gamma(s)=1/s-\gamma+O(s)$ at zero). Quantitative Mertens, obtained by partial summation from the prime number theorem with its classical remainder, gives $D_H=c_o\log H+o(1)$, including the odd-prime factor $1/2$. Exponentiating (5) now gives (1). There is no limit in $x$ or derivative hypothesis in (1).
