# Primorials and nearly primorial moduli at power starts

Fix $d\ge2$, and write $P(X)=\prod_{p\le X}p$. The [one-sided power-start result](../square-restricted-jacobsthal/README.md) can be sharpened to the following support statement. For every sufficiently large $X$, one can take a squarefree $n=P(X)E$ with

$$\omega(E)\ll_{d,\epsilon} X^{1/2+\epsilon},\qquad
   \log E\ll_{d,\epsilon} X^{1/2+\epsilon},\qquad
   j_d(n)\gg_d X\log X\,\frac{\log_3 X}{\log_2 X}.$$

All primes in $E$ are larger than $X$ and have size at most $X^{2d-1+o(1)}$. For odd $d$ one may take $E=1$. In every case a prime base $s$ can witness the gap, since all imposed root classes are units.

## Completing the initial range

Start with the published Maier–Rassias power-residue construction with parameter $x$ and height $y=c_dx\log x\log_3x/\log_2x$. Their Theorem 3.1 with Lemma 3.2 gives the $O_d(x/\log x)$ missed offsets in $(x,y]$. As in the companion proof, the extra offsets $2\le u\le x$ that survive are either $z$-smooth or primes in $(x/2,x]$, and are $O_d(x/\log x)$ in number as well. Put $t=u-1$, so the unshifted congruence to solve on every repair row is $s^d\equiv-t\pmod p$. Denote the combined stock by $T$, and fix $D$ with $|T|\le D x/\log x$.

Choose a fixed large $B=B(d,D)$ and put $X=2Bx$. Reserve all primes $p\in (Bx,2Bx]$ satisfying $p\equiv-1\pmod{8d}$. By the prime number theorem in this fixed arithmetic progression their number $M$ exceeds $8D x/\log x$ for sufficiently large $x$. None has been assigned on the original interval of primes. The power map on their nonzero residues has kernel size $\gcd(d,p-1)=\gcd(d,2)$. For odd $d$ every nonzero target is available. Each $t\le y$ is divisible by at most one reserve prime. All the offsets can consequently be assigned distinct reserve labels, proving the full primorial result for odd $d$.

## Counting exceptional square classes

For even $d$, nonzero $d$-th powers are precisely the nonzero quadratic residues at these reserve primes. The number of integers $1\le t\le y$ for which fewer than $M/4$ reserve primes satisfy $(-t/p)=1$ is $O_{d,B,\epsilon}(x^{1/2+\epsilon})$. We supply the estimate directly to keep the sign and the offset independent of the presentation of the exceptional set in the prime-gap papers.

Write $t=a^2 2^e u$ with $e\in\{0,1\}$ and $u$ odd squarefree. Since $p> Bx>\sqrt y$, it does not divide $a$. On a fixed residue class modulo 8, quadratic reciprocity identifies $(-t/p)$ with a fixed sign (depending on $e,u$) times the Jacobi symbol $(p/u)$. This identity also holds with both symbols zero if $p\mid u$. With the indicated coefficients supported on reserve primes, the real-character large sieve gives

$$\sum_{u\le y\atop u\ \mathrm{odd\ squarefree}}\left|\sum_{p\ \mathrm{reserved}} (p/u)\right|^2
 \ll_{\delta} (xy)^{\delta}(x+y) M.$$

There are at most $2\sqrt y$ values of $t$ per odd squarefree $u$. Failure at $t$ implies absolute character sum at least $M/2-1$, since at most one reserve prime divides $t$. With $y=x^{1+o(1)}$ and $M\asymp_{B,d}x/\log x$, division by $(M/2-1)^2$ gives the claimed estimate after choosing $\delta$ small. This is the squarefree large-sieve argument used by Ford, Heath-Brown and Konyagin, here applied to the full positive offset range and to this explicit progression. See [their Lemma 2.3 and calculation (4)](https://arxiv.org/pdf/1411.6543).

Assign distinct labels to all good offsets in $T$; the number already assigned is below $M/4$. For the exceptional offsets, apply the elementary polynomial repair in the companion proof, avoiding every prime through $X$ and all earlier repairs. Its example $N=\lceil x\log^2x\rceil$ and $t\le y=x^{1+o(1)}$ give the stated size of each exceptional label. The number of such labels is $O(X^{1/2+\epsilon/2})$, so their total logarithm is $O(X^{1/2+\epsilon})$. Assign the value 1 to the root on any unused prime of the primorial. CRT gives a unit residue modulo the entire squarefree modulus; Dirichlet's theorem supplies arbitrarily large prime representatives. Since $X=2Bx$ with fixed $B$, this proof applies to every sufficiently large real cutoff.

Under GRH for the Dedekind zeta functions of the splitting fields $\mathbb Q(\zeta_d,(-t)^{1/d})$, full primorials also suffice in even degrees. These fields have degree bounded in terms of $d$ and logarithmic discriminant $O_d(\log(2t))$, by the binomial discriminant and the compositum bound. Effective Chebotarev then supplies $\gg_d X/\log X$ completely split unramified primes in a fixed dyadic interval of size $X$ uniformly for every $t\le X^{1+o(1)}$. Choose the size of the reserve as above, and assign one distinct splitting prime per missed offset. The unconditional assertions above require only the published sieve construction, the quadratic large sieve and the stated elementary repair.

The conditional effective Chebotarev estimate is given, for example, by [Grenié and Molteni, An explicit Chebotarev density theorem under GRH](https://www.sciencedirect.com/science/article/pii/S0022314X19300174).
