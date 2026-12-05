# How the shape of a window affects its coprime count

Fix an integer modulus $N\ge1$ and a finite set $S$ of $h$ integer sites. Choose $b$ uniformly modulo $N$, and put
$$
U_S(b)=\#\{t\in S:\gcd(b+t,N)=1\}.
$$
For **every** such $N$ and $S$, a consecutive interval $I$ of $h$ sites minimizes $\operatorname{Var}(U_S)$. The result includes $h>N$ and distinct sites with the same residue modulo $N$. The mean is $h\varphi(N)/N$ for every shape.

## Exact excess variance and equality

Write $Q=\operatorname{rad}(N)$ for the product of the distinct prime factors of $N$, with $\operatorname{rad}(1)=1$. The unit indicator is $Q$-periodic. A uniform shift modulo $N$ induces a uniform shift modulo $Q$. For $e\mid Q$ let
$$
w_e=\prod_{\substack{q\mid Q/e\\q\ {\rm prime}}}(q-2),\qquad
n_{e,r}=\#\{t\in S:t\equiv r\bmod e\},\qquad
a_e=\lfloor h/e\rfloor .
$$
Then the exact excess over a consecutive interval is
$$
Q\big(\operatorname{Var}(U_S)-\operatorname{Var}(U_I)\big)
 =\sum_{e\mid Q}w_e\sum_{r\bmod e}
 (n_{e,r}-a_e)(n_{e,r}-a_e-1).
$$
The products here use ordinary signed integer differences. Each product of these consecutive integers is nonnegative. Equality holds precisely when every $n_{e,r}$ is $a_e$ or $a_e+1$ at every divisor with $w_e>0$. If $Q$ is odd, all divisors have positive weight. If $Q$ is even, exactly the even divisors do. For example $S=\{0,3\}$ at $Q=6$ has minimum variance although its counts modulo 3 are $(2,0,0)$.

To prove the formula, two marked sites at difference $d$, including $d=0$, are simultaneously coprime to $Q$ for exactly
$$
C_Q(d)=\prod_{q\mid Q}(q-2+\mathbf 1_{q\mid d})
      =\sum_{\substack{e\mid Q\\e\mid d}}w_e
$$
starting residues. The product is over primes. The Chinese remainder theorem gives the first equality by counting the allowed shifts separately modulo each prime. Expanding the product gives the second. Summing over all ordered pairs of sites gives
$$
Q\,\mathbb E U_S^2
 =\sum_{e\mid Q}w_e\sum_{r\bmod e} n_{e,r}^2.
$$
For a consecutive interval, writing $h=e a_e+b_e$ with $0\le b_e<e$, exactly $b_e$ classes contain $a_e+1$ sites and the others contain $a_e$. Thus the interval's inner sum of squares equals $e a_e^2+(2a_e+1)b_e$. Subtraction, using $\sum_r n_{e,r}=h$ and the common mean, gives the claimed formula.

In particular, with $b_e=h\bmod e$, the interval variance itself is
$$
\operatorname{Var}(U_I)=\frac1Q\sum_{e\mid Q}
w_e\,\frac{b_e(e-b_e)}e.
$$
Indeed $\sum_{e\mid Q}w_e/e=\prod_{q\mid Q}(q-2+1/q)=\varphi(Q)^2/Q$, so the squared mean cancels. This is the classical squarefree interval variance formula in residue-count form. The previous diagonal tables agree with it at all 62 recorded cutoffs. [Gorodetsky, Section 1.6.1 and equation (1.21)](https://doi.org/10.1007/s00209-024-03601-w)

## Inserting one sieving prime

Let $p$ be any prime with $p\nmid N$. Compare a uniform length-$(p-1)$ interval modulo $N$ with a uniform length-$p$ interval modulo $Np$. **The means are equal. The variance increases strictly if and only if $N$ has a prime factor smaller than $p$.**

By the Chinese remainder theorem the start modulo $N$ is independent of the one residue chosen modulo $p$. The latter deletes exactly one of the $p$ sites, uniformly. Conditional on deleting site $j$, the surviving shape before sieving by $N$ is $S_j=\{1,\ldots,p\}\setminus\{j\}$. All these shapes have size $p-1$ and the same mean. Hence the new variance is the average of $\operatorname{Var}_N(U_{S_j})$. Each term is at least the length-$(p-1)$ interval variance.

For any divisor $1<e<p$ of $Q$ with $w_e>0$, write $p=me+t$ where $m\ge1$ and $1\le t<e$. Before deletion, $t$ classes contain $m+1$ sites and $e-t$ classes contain $m$. Deleting any of the $m(e-t)$ sites in a smaller class leaves both a class of size $m-1$ and a class of size $m+1$. The excess sum of squares for that divisor is exactly two. All other deletions leave the classes balanced. Divisors $e>p$ remain balanced after every deletion, and $e=p$ cannot divide $Q$. Therefore
$$
\Delta_{N,p}=\frac{2}{pQ}
\sum_{\substack{e\mid Q\\1<e<p}}
w_e\,\lfloor p/e\rfloor\,(e-(p\bmod e)).
$$
If all prime divisors of $N$ exceed $p$, the sum is zero. If $N$ has a prime divisor below $p$, take $e=2$ when $N$ is even and take such a prime divisor $e$ when $N$ is odd. The corresponding term is positive. This proves the criterion, including $N=1$ where all counts are deterministic. Setting $Q=P_{p-1}$ recovers the earlier [diagonal prime-step result](README.md).

## Equal minimum variances can have different empty probabilities

Take the actual primorial $Q=13\#=30{,}030$ and 16 sites. Move just the last site of $I=\{0,\ldots,15\}$ to 17, giving $S=\{0,\ldots,14,17\}$. The full histograms are

| Number of coprime sites | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Consecutive interval | 28 | 1,020 | 6,642 | 12,848 | 8,148 | 1,344 | 0 |
| One moved site | 26 | 990 | 6,657 | 12,968 | 8,028 | 1,326 | 35 |

Each row has the same first-moment sum $92{,}160$ and second-moment sum $307{,}188$. Both shapes therefore attain exactly the same minimum variance, $4{,}063{,}278/5{,}010{,}005$. The one-site change still reduces the number of empty starts from 28 to 26. This example distinguishes the general variance theorem from the empty-window quantity in the Erdős 687 reduction.

Even convex functions can order two variance-minimizing shapes in opposite directions. At $Q=15$ and $h=7$, use $I=\{0,\ldots,6\}$ and $S=\{0,1,2,4,5,8,9\}$. Their counts at occupancies $2,3,4,5$ are $(0,6,7,2)$ and $(1,3,10,1)$, respectively. Across 15 shifts the sums of $(U-3)_+$ are 11 and 12, and the sums of $(U-4)_+$ are 2 and 1. Their means and variances agree.

## Finite distribution comparisons

The exact diagonal histograms support a stronger finite check. For each of the 15 prime steps $7\le p\le61$ and every integer threshold $1\le t<\max U$ on the combined support, the data give
$$
\mathbb E (U_p-t)_+ > \mathbb E (U_{p-1}-t)_+ .
$$
The thresholds give 124 strict comparisons in total. At and beyond the outer thresholds the two expectations agree by equality of means or by vanishing. Every convex function on this finite integer support is a linear term plus a nonnegative combination of the functions $u\mapsto(u-t)_+$, by taking its second differences. Thus these *15 recorded diagonal transitions* obey convex order. At $t=1$ the inequality is exactly the observed increase in empty probability, because $(u-1)_+=u-1+\mathbf1_{u=0}$ for nonnegative integer $u$.

These 124 strict inequalities remain true after adjoining any finite set of larger primes to both moduli. For a different starting wheel the empty probability can decrease at a prime step. [Exact thinning identity and a family of counterexamples](LATE-PRIMES.md)

The [exact verifier](check_shapes.py) compares the divisor formula and its equality criterion with direct gcd evaluation on all 65,534 subsets of residues across moduli 1 through 15. It checks 287 coprime modulus-and-prime transitions with $1\le N\le30$ and prime $p\le31$, and evaluates the 124 convex-order inequalities against the existing integer CSV. Run it from this directory with `python3 -I check_shapes.py`.
