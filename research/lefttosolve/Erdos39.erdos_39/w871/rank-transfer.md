# Transferring an infinite Sidon sequence to dyadic blocks

There is one family of finite Sidon blocks $B_j\subseteq[2^j,2^{j+1})$ whose sets
of positive differences are pairwise disjoint and whose sizes satisfy
$$
\lim_{j\to\infty}\frac{\log_2|B_j|}{j}=\sqrt2-1.
$$
The input is Cilleruelo's construction of a Sidon sequence $A$ of positive
integers with $A(x)=x^{\sqrt2-1+o(1)}$, where $A(x)=|A\cap[1,x]|$.
The argument below transfers that published bound to the block conditions.

Enumerate $A$ increasingly as $a_1,a_2,\ldots$. Put $n_j=A(2^j)$ and define
$$
t_j=\left\lfloor\frac{n_j}{(j+1)(j+2)}\right\rfloor,\qquad
R_j=\sum_{i=0}^j t_i,\qquad R_{-1}=0.
$$
Monotonicity of $n_j$ and telescoping give
$$
R_j\le n_j\sum_{i=0}^j
\left(\frac1{i+1}-\frac1{i+2}\right)
=n_j\left(1-\frac1{j+2}\right)\le n_j.
$$
Thus every rank assigned through scale $j$ is available among the first $n_j$
elements. When $t_j>0$, take the rank interval
$C_j=\{a_{R_{j-1}+1},\ldots,a_{R_j}\}$ and set
$$
B_j=\{2^j+x-\min C_j:x\in C_j\}.
$$
These integers lie between $2^j$ and $2^{j+1}-1$, inclusive, since
$1\le\min C_j\le\max C_j\le2^j$. When $t_j=0$, set $B_j=\{2^j\}$ and consume no rank.

Translation preserves the Sidon property and all within-block differences.
In a Sidon set, two positive differences $x-y=u-v$ force $x=u$ and $y=v$:
the equality $x+v=u+y$ identifies the unordered pairs, and the other matching
would give $x=y$. Distinct nonempty rank intervals share no elements. Hence their
positive differences cannot coincide. A singleton contributes no positive differences.

Let $\alpha=\sqrt2-1$. Since $\log_2 n_j=\alpha j+o(j)$ and
$\log_2((j+1)(j+2))=o(j)$, the unfloored quotient is $2^{\alpha j+o(j)}$ and
tends to infinity. Taking the floor preserves the exponent. This proves the
displayed limit for $|B_j|=\max(1,t_j)$.

Consequently the **same family** has $|B_j|\ge2^{\beta j}$ for all sufficiently
large $j$, for each fixed $0<\beta<\alpha$. For a fixed $\beta$ one may thin
those late blocks to exactly $\lfloor2^{\beta j}\rfloor$ points and use
singletons at the finitely many earlier scales. Equivalently, the unthinned
family satisfies $|B_j|\ge c_\beta 2^{\beta j}$ at every scale for some
$c_\beta>0$, obtained by taking the minimum of 1 and the finitely many early
ratios. For $\beta\le0$, nonemptiness already gives that lower bound with
$c_\beta=1$.

The registered cardinality requires at least $2^{j/2}/(j+2)^2$ points, which has
exponent $1/2$. This transfer gives the published exponent $\sqrt2-1$. It uses
Cilleruelo's theorem as external mathematical input and leaves both its Lean
formalization and the larger registered exponent open in this work. Independent
translations preserve the difference conditions checked here; they provide no
control over equal sums involving points from different blocks.

Javier Cilleruelo, “Infinite Sidon sequences,” *Advances in Mathematics* **255**
(2014), 474–486. [Published article](https://doi.org/10.1016/j.aim.2014.01.011)
· [arXiv:1209.0326](https://arxiv.org/abs/1209.0326)
