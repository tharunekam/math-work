# Uniform transfer to every prescribed finite Sidon prefix

Let $F$ be a finite Sidon subset of the natural numbers, write $f=|F|$, and choose $B=\max(F\cup\{1\})$. For any integer $m>2B+2$ put
$$
K=3m+6B,\qquad r=m+2B,\qquad \rho=K/m,\qquad
\phi(x)=K\lfloor x/m\rfloor+r+(x\bmod m).
$$
For **every** finite or infinite Sidon set $S$ there is a set $U\subseteq\phi(S)$ with $|U|\le s=\binom f2$ such that
$$
A=F\cup (\phi(S)\setminus U)
$$
is Sidon and has $F$ as its first $f$ marks. The same constants work for every $S$.

## Deleting conflicts

Equality of two pair sums in $\phi(S)$ forces equality of their sums of low digits modulo $K$. These sums lie in $[0,2m-2]$ and therefore agree as integers. The sums of the high digits also agree, so the preimage sums are equal. Since $S$ is Sidon and $\phi$ is strictly increasing, its image is Sidon.

Mixed sums with one old and one new mark have residues in $[m+2B,2m+3B-1]$ modulo $K$. New–new sums have residues in the reduction of $[2m+4B,4m+4B-2]$. Its portion above $K-1$ wraps into $[0,m-2B-2]$, which is below the mixed range. Old–old sums are at most $2B$, and every new mark exceeds $2B$.

It remains to separate two mixed sums. For each positive difference $h$ of $F$, if $v-u=h$ with $u<v$ in $\phi(S)$, place the upper endpoint $v$ in $U$. There is at most one such pair for each $h$. The old set has $s$ positive differences, including zero such differences when $f\le1$. Once $U$ is removed the old and surviving positive difference sets are disjoint. Equal mixed sums must have the same old and new summands. These arguments include doubles in both old–old and new–new sums.

## Exact counting and lower and upper limits

For integers $x\ge r$ the largest preimage mark that could map at most to $x$ is
$$
I(x)=m\lfloor(x-r)/K\rfloor+\min((x-r)\bmod K,m-1).
$$
In particular, with $A(x)=|A\cap[1,x]|$, the exact identity is
$$
A(x)=|F\cap[1,x]|+|S\cap[0,I(x)]|-|U\cap[1,x]|.
$$
The preimage interval includes zero because $\phi(0)=r>0$. Uniformly over all $x$ and $S$,
$$
A(x)=S(\lfloor x/\rho\rfloor)+O_{F,m}(1).
$$
Indeed, writing $x-r=Kh+v$ with $0\le v<K$ gives $I(x)=mh+\min(v,m-1)$, while $x/\rho=mh+(v+r)/\rho$. Their difference is bounded by a constant depending only on $m,r,\rho$. Moving the cutoff by a bounded distance changes any integer-set count by at most that distance rounded up. Cutoffs below $r$ contribute another fixed bound.

Write $w(x)=\sqrt{x/\log x}$ for $x>1$. Since $w(\lfloor x/\rho\rfloor)/w(x)\to\rho^{-1/2}$ and every natural number occurs as $\lfloor x/\rho\rfloor$ for some integer $x$ ($\rho>1$), we obtain **equalities**
$$
\liminf_{x\to\infty}\frac{A(x)}{w(x)}
=\rho^{-1/2}\liminf_{x\to\infty}\frac{S(x)}{w(x)},\qquad
\limsup_{x\to\infty}\frac{A(x)}{w(x)}
=\rho^{-1/2}\limsup_{x\to\infty}\frac{S(x)}{w(x)}.
$$
These formulas include infinite values. Choosing $m$ large yields a factor as close to $1/\sqrt3$ as desired. Each choice of $m$ gives its own set $A$.

## Same-horizon comparison of finite optima

Use zero-based ranks. Let $d_H$ be the minimum of $\max_{0\le k\le H}a_{2^k}/((k+1)4^k)$ over all strictly increasing Sidon tuples through index $2^H$. Let $d_H(F)$ denote the corresponding minimum among increasing Sidon lists of length at least $\max(f,2^H+1)$ beginning with the sorted $F$. Lists may be truncated after this required length. They exist by appending marks exceeding twice the previous maximum. The minimum exists because all competing relevant marks are bounded by any one candidate's score times $(H+1)4^H$, and any fixed part of $F$ past rank $2^H$ is already specified.

Set
$$
e=\max(0,s-f),\qquad t=\lceil\log_2(e+1)\rceil .
$$
If $S$ is a finite or infinite tuple indexed by $a_j$, let $b_n$ be the increasing enumeration after gluing. For $n\ge f$, if the source extends to index $n+e$, then $b_n\le\phi(a_{n+e})$: the $n+e+1$ initial source marks lose at most $s$ points and gain $f$ old marks. For earlier $n$, the bound $b_n\le B<r$ suffices. In addition, $2^k+e\le 2^{k+t}$, and $\phi(x)\le\rho x+r$. Thus an original coefficient $D$ through horizon $H+t$ gives a new coefficient $r+\rho 4^t(t+1)D$ through horizon $H$.

We can dispense with the extra horizon. Start with any tuple achieving $d_H$ and set $n_*=2^H$. Append $e$ marks in order by replacing the terminal maximum $M$ with $2M+1$ at each append. Any old sum is at most $2M$. A mixed sum is at least $2M+1$ and at most $3M+1$, and the new double is $4M+2$. Hence each enlarged tuple stays Sidon. After $e$ appends its maximum is at most $2^e(M+1)$.

For $k\le H$, put $j=\min(H,k+t)$. If $2^k+e\le n_*$ then $a_{2^k+e}\le a_{2^j}$. Otherwise $j=H$, and the enlarged tuple has $a_{2^k+e}\le 2^e(a_{2^H}+1)$. In both cases the mark is bounded by $2^e(d_H(j+1)4^j+1)$. The resulting union has at least $n_*+1$ points and includes the whole prefix. Combining the rank and image estimates yields
$$
d_H\ \le\ d_H(F)\ \le\ r+\rho 2^e+\rho 2^e4^t(t+1)d_H
\quad\text{for every }H.
$$
In particular $d_H(F)=\Theta_F(d_H)$ uniformly in $H$ after fixing $m$, since $d_H\ge1$. When $f\le3$, $e=t=0$ and the direct rank estimate gives the sharper $d_H(F)\le r+\rho d_H$. This argument also covers the empty prefix; there $d_H(\varnothing)=d_H$ directly.

## Polynomial-cost padding

For $e\ge1$, an alternative pad costs only $P_e(M+1)$ with $P_e=16e^2+2$. Let $q_0<\cdots<q_{e-1}$ be any nonnegative integer Sidon ruler. Append
$$
y_j=(4M+3)q_j+2M+1
$$
to the original tuple bounded by $M$. Every new mark exceeds $M$. Modulo $4M+3$, the three types of sums have residues in $[0,2M]$, $[2M+1,3M+1]$, and $\{4M+2\}$, respectively. The mixed residue determines the old summand, and equality between two new sums reduces to the Sidon property of the $q_j$. This separation works when zero is an old mark and when sums have equal summands.

One elementary choice is $q_j=(2e^2+1)j+j^2$: the low-digit sum is smaller than $2e^2+1$, so equality of two sums gives equal sums and sums of squares of the indices, hence equal unordered pairs. This gives a pad of order $e^3(M+1)$ without choosing a prime. For the quadratic bound choose an odd prime $p$ with $e\le p<2e$ for $e\ge3$ by Bertrand's postulate, and take $p=3$ for $e=1,2$. Set $q_j=2pj+(j^2\bmod p)$ for $0\le j<e$. Since each residue is below $p$, the sum of the two indices and the sum of the two residues can be recovered from a pair sum. Equality gives equal index sums and equal sums of squares modulo $p$. In odd characteristic it gives equal products, hence equal unordered roots of the same quadratic in the field. The index representatives recover the integers. The $q_j$ are increasing and below $4e^2$ (including $e=1,2$), proving the bound on $y_j$.

Thus $2^e$ can everywhere in the same-horizon upper bound be replaced by
$$
P=\min(2^e,16e^2+2).
$$
For $2^H\ge2e$ there is a further improvement: all dyadic ranks except possibly $2^H$ have $2^k+e\le2^H$. The lower-rank estimates then use the original tuple, incurring only the factor $4^t(t+1)$, and the terminal estimate incurs only $P$. In this range
$$
d_H(F)\le r+\rho P+\rho\max(P,4^t(t+1))d_H .
$$
For the empty prefix, no construction is needed.

## Comparison with thinning in place

In [the thinning construction](PREFIX-BY-THINNING.md), all surviving marks keep their original locations. Its uniform guarantee of retaining at least a fraction $1/(f+1)$ of the tail cannot in general be increased even for $f=1$. Take $S=\{2^j:j\ge0\}$ and $F=\{0\}$. The powers of two are Sidon by uniqueness of binary expansions. If $G\subseteq S$ and $F\cup G$ is Sidon, $G$ cannot contain both $2^j$ and $2^{j+1}$: the double $2^j+2^j$ would equal $0+2^{j+1}$. Among the first $N$ powers at most $\lceil N/2\rceil$ survive, and retaining the even-indexed powers attains that bound. This sharpness concerns proportions of *marks*, not the critical lower density of the powers of two, which is zero.

The same-horizon estimate quantitatively relates the escape rate to that of any prescribed prefix. In particular, a fixed prefix whose optimal coefficients diverge would settle Erdős 1191(i) for all Sidon sets by the finite compactness equivalence. The estimate itself leaves divergence of these coefficients unresolved.
