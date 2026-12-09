# Mean multiplicity of the extremal physical gaps

Let $N_k(a)$ count the squarefree moduli of rank $k$ realizing the maximum gap at the positive integer $a$. Put $L=\log\log X$ and write $B_1$ for the prime Mertens constant. For each of the fourteen classified ranks, the first two terms of the mean over **all** possible integer starts have the form
$$
\frac1X\sum_{1\le a\le X}N_k(a)
=A L^D+(D B_1 A+R)L^{D-1}+o(L^{D-1})\quad(D\ge1).
$$
The maximum number of anonymous positions $D$ is at most three. Both $A$ and $R$ are rational. At $D=0$ the mean is $A+O(1/X)$ by periodicity. [Exact coefficients for all ranks](mean-coefficients.json).

For example at rank 24, restrict the mean to the two congruence classes admitting a maximum gap and let $F$ be their common fixed prime set. The two holes are 116 and 120. On these classes
$$
\mathbb E N_{24}(a)=L^2+2\left(B_1-\sum_{p\in F}\frac1p\right)L+o(L).
$$
The unconditional leading coefficient is $1/3040089217324501657463198555505$.

## Contribution of one congruence system

Let the fixed congruences use a finite set $F$ of primes and let $t$ be a hole offset. Every $a+t$ on the corresponding progression avoids all primes in $F$. For $p\notin F$ the congruence $p\mid a+t$ has conditional frequency $1/p+O_F(1/X)$. The constant in this bound can depend on the fixed progression modulus. There are $O(X/\log X)$ relevant primes. Summing the individual errors and using the prime harmonic sum gives
$$
\mathbb E\omega(a+t)=L+B_1-\sum_{p\in F}p^{-1}+o(1).
$$
With a fixed lower prime cutoff $m$ and every prime of $F$ below $m$, the corresponding correction for $\omega_{\ge m}$ is $B_1-\sum_{p<m}1/p$. The shift changes the upper endpoint of the prime sum by a bounded quantity. [Mertens' theorem in Tao's notes, Theorem 15](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/).

For distinct offsets $t$ in a fixed system, write $U_t=\omega(a+t)-L$. The [joint moment comparison](MULTIPLICITIES.md) gives $\mathbb E(U_s U_t)=o(L)$ for $s\ne t$ and every fixed absolute moment of order $r$ is $O(L^{r/2})$. In detail, the truncated variables divided by $\sqrt L$ have convergent joint moments by CRT comparison. The deleted tail after that normalization is deterministically $O(L^{-1/4})$, and fixed even moments bound the change in all lower mixed moments by Hölder's inequality. The same reasoning applies with the cutoff $m$. Expanding a product of $D$ factors $L+U_t$, each mixed quadratic term contributes $o(L^{D-1})$. Terms involving at least three centered factors contribute $O(L^{D-3/2})$. The constant and linear terms give the displayed two coefficients.

## Two rational evaluations

For each support pattern with $j$ anonymous sites, fixed prime set $F$ and $o$ oriented phases, add $o/\prod_{p\in F}p$ to $A_j$. With $m=(H(k)-2)/2$ the full normalized-state formula gives
$$
A=A_D,\qquad R=A_{D-1}-D A_D\sum_{p<m}p^{-1}.
$$
Independently, from the [108 unrestricted-product terms](COMPRESSED-MULTIPLICITY.md), give each term signed weight $w=\pm1/\prod_{p\in F}p$ and degree equal to its number of holes. Summing the progression calculation gives
$$
A=\sum_{\deg=D}w,\qquad
R=\sum_{\deg=D-1}w-D\sum_{\deg=D}w\sum_{p\in F}p^{-1}.
$$
Run `node mean_coefficients.mjs` to compare both exact rational evaluations and the archived output. The two inputs are the 973 support patterns of the full phase census and the 102 reduced physical systems with their explicitly computed overlaps.
