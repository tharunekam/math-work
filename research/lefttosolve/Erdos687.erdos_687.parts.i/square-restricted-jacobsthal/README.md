# Long coprimality gaps starting at perfect powers

For a positive integer $n$ and fixed $d\geq 2$, let $j_d(n)$ be the least positive $M$ for which every list $s^d+1,\ldots,s^d+M$ contains an integer coprime to $n$. Put $H_d(k)=\max_{\omega(n)=k}j_d(n)$. The suggested bound $j_2(n)\ll\log n$ in [MathOverflow 70307](https://mathoverflow.net/questions/70307) fails. For each fixed $d$ there are arbitrarily large squarefree $n$ with

$$j_d(n)\gg_d \frac{\log n\,\log_2 n\,\log_4 n}{\log_3 n}.$$

Here $\log_j$ means the $j$-fold iterated logarithm. This bound concerns the original asymptotic question. The site's registered Lean statement asks for a comparison and the example $n=42$. Paseman's answer already gives the residue criterion at prime powers, several examples, and invariance under replacing a modulus by its radical. The estimates below use the published power-residue sieve of Maier and Rassias. The finite rank enumeration is a separate calculation.

## Distinct polynomial-size repair primes

Fix $A,C,D>0$. For $1\le t\le x^A$, after excluding all primes $p\le Cx$ and any set of at most $Dx/\log x$ additional primes, some prime $p\le 1+d^d t^{d-1}(2x\log^2 x)^d$ admits $b^d\equiv-t\pmod p$, with $b$ nonzero. All estimates here are uniform in $t$ and in the extra excluded set.

Take $N=\lceil x\log^2 x\rceil$ and $F(j)=1+d^d t^{d-1}j^d$ for $1\le j\le N$. A prime dividing $F(j)$ divides neither $dt$ nor $j$. Every root modulo $p$ is simple, so there are at most $d$ roots modulo every $p^a$. Its contribution to $\sum_{j\le N}\log F(j)$ is at most

$$dN\frac{\log p}{p-1}+d\log F(N).$$

This follows by counting at most $d(N/p^a+1)$ values at level $p^a$. For all $p\le Cx$ the first terms sum to $dN(\log x+O_C(1))$ by Mertens' estimate. The second terms total $O_{A,C,d}(x)$ by Chebyshev. For each extra excluded prime one can assume $Cx<p\le F(N)$; monotonicity of $(\log p)/(p-1)$ and the size bound on that set give total $O_{A,C,D,d}(N)$. But $\sum_{j\le N}\log F(j)\ge d\log(N!)\ge dN(\log N-1)$, leaving a positive surplus of order $N\log_2 x$. Thus a fresh prime divides some $F(j)$. Since $tF(j)=(dtj)^d+t$, use $b=dtj$.

## Application to the Maier–Rassias precover

We use [Maier and Rassias, J. Functional Analysis 272 (2017), 2659–2696](https://doi.org/10.1016/j.jfa.2016.08.014), [paper, section 3](https://arxiv.org/pdf/1512.03936). Fix a sufficiently small positive $c$ supplied by Theorem 3.1, and set $y=cx\log x\log_3 x/\log_2 x$. That theorem gives one class $a_p=1-b_p^d\pmod p$ for each prime in its two active ranges. For every other prime $p\le x$, take $a_p=0$ and $b_p=1$. For offsets $t=u-1$, membership $u\equiv a_p\pmod p$ implies $b_p^d+t\equiv0\pmod p$. Lemma 3.2 bounds the number of survivors for $x<u\le y$ by $O_d(x/\log x)$.

For completeness the same bound accommodates the initial segment $2\le u\le x$. The zero classes include all primes up to $\log^{20}x$ and all primes in $(z,x/2]$, where $z=x^{\log_3x/(4\log_2x)}$. A nonsmooth survivor must have a prime factor larger than $x/2$ and its remaining cofactor is smaller than $2y/x<\log^{20}x$. The cofactor is 1. The prime survivors below $x$ thus number at most $\pi(x)$, and the $z$-smooth survivors are $o(x/\log x)$ by the smooth-number estimate preceding Lemma 3.2. Altogether at most $D_dx/\log x$ positive offsets $t\le\lfloor y\rfloor-1$ remain.

Apply the repair lemma once per surviving offset, each time avoiding the primes through $x$ and all previous repairs. The new primes are $x^{O_d(1)}$. Their individual $d$-th roots and the already selected roots $b_p$ combine by CRT into a positive integer $s$. Let $n$ be the product of the primes through $x$ and all the repair primes. Every $s^d+t$ over the full interval shares a prime divisor with $n$. Chebyshev and the number of repairs give $\log n\asymp_d x$. Substituting this into $y$ proves the claimed lower bound. In particular, for all sufficiently large $k$ the number-of-prime-factors version gives $H_d(k)\gg_d k(\log k)^2\log_3 k/\log_2 k$ by choosing $x=c'_d k\log k$ and padding to exactly $k$ primes. The proved range of starts is one-sided. [Ford, Heath-Brown and Konyagin](https://arxiv.org/abs/1411.6543) previously obtained long two-sided intervals of composite numbers around perfect powers. The Maier–Rassias prime-gap theorem concerns prime bases; this application uses their explicit local congruences to obtain a common small-logarithm modulus.

## Exact square-start values

For ranks 1 through 25 the values of $H_2(k)$ are

```
2 4 6 10 13 18 23 28 35 42 52 58 65
73 82 97 107 114 128 142 159 166 190 202 223
```

The lower certificates give specific integers $s,n$, their complete prime supports and local square roots. For each pair the first coprime number after $s^2$ occurs at the stated offset. For the upper bound on a window of $W$ sites the only rows covering two sites have prime spacing $p<W$. For each such prime enumerate every distinct residue $-s^2\bmod p$ (including zero). An arbitrary unserved site can always be paid for singly with a new prime by the repair lemma, or simply by taking a divisor of $tM^2+1$ with $M$ divisible by all forbidden primes. Any class hitting at most one currently unserved site can therefore be postponed and replaced by a singleton. The Boolean search can close when the number of sites exceeds the sum of the largest remaining row capacities, including one-point placeholders. Excluding $W=H_2(k)$ and producing $W-1$ covered sites proves equality.

The primary source-order search and the attached C++ verifier use different branch orders. The [exact output and lower witnesses](square-ranks.json), [C++ verification](verify_upper.cpp) and [Python arithmetic checker](verify.py) use only integer arithmetic. The C++ search verifies the upper obstructions from their widths without reading the witnesses or the original branch counts. The GitHub Actions workflow retains its output.

## Comparison with unrestricted ranks

At every rank $5\le k\le43$, $H_2(k)<H(k)$. Equality holds for $1\le k\le4$. This additional finite consequence uses the ordinary full-gap starting classes obtained in [the all-rank census](https://github.com/tharunekam/math-work/pull/541) and [the physical-start calculation](https://github.com/tharunekam/math-work/pull/536), based on Ziller's and Ziller–Morack's published exhaustive balanced tables. For each CRT cylinder, a positive square start is possible precisely when every prescribed residue is a square modulo its prime. This is necessary locally and sufficient by independent choices of roots and CRT. Among the 296 distinct cylinders of ranks 2 through 43, the only compatible ones are the unique cylinder at each of ranks 2, 3 and 4. The [input classes](ordinary-starts.json) record the physical start, the integer immediately before the first required nonunit. Rank one is immediate from an odd square followed by an even number. The exact square-start upper and lower calculations through 25 are independent of the ordinary-case table.
