# Fixed local residues for distinct multiples in intervals

For a nonempty fixed finite set of integers $S$, write $Q_N=\operatorname{lcm}(1,\ldots,N)$. Allow a starting point $m$ whenever, for each maximal prime power $p^e\le N$ (one power per prime), $m$ agrees modulo $p^e$ with some element of $S$. Let $W_S(N)$ be the smallest $H$ for which every allowed $m$ admits distinct positions $1\le y_d\le H$ satisfying $d\mid m+y_d$ for every $1\le d\le N$. All lengths count slots. Let $F(n)$ be the analogous width with unrestricted starting points. All logarithms below are natural.

For a singleton $S=\{c\}$ we have $N\le W_S(N)\le N+O_c(1)$. Every fixed $S$ with $r=|S|\ge2$ satisfies
\[
 N\exp\!\left[\left(\tfrac12\log 2-o(1)\right)
 \frac{\log\log N}{\log\log\log N}\right]
 \le W_S(N)\le
 N\exp\!\left[(r\log 2+o(1))\frac{\log N}{\log\log N}\right].
\]
In particular the exponent is one throughout, while the normalized worst width diverges as soon as two distinct labels are available. A finite transference estimate also holds. With $n=\lfloor(\log N)/4\rfloor$,
\[
 \frac{W_S(N)}{N}\ \ge\ (1-o(1))\,\frac{F(n)}{n}
 \qquad (|S|\ge2).
\]

## Upper bound

For a singleton, $m\equiv c\bmod Q_N$. If $c<0$, take $y_d=d-c$. If $c\ge0$ and $N>c$, assign the targets $d$ to all rows $d>c$ in the model interval starting at $c$. Reserve disjoint consecutive blocks beyond $N$, one of length $d$ for each $1\le d\le c$, and take a multiple of $d$ in its block. The lower bound follows from the number of rows.

For general $S$, define $G(y)=\prod_{s\in S}(y+s)$. If $d\mid m+y$, each prime power dividing $d$ divides at least one factor of $G(y)$, so $d\mid G(y)$. Remove the at most $r$ positions at which $G$ is zero. In an interval of $NB$ positions each row meets at least $B-r$ remaining positions. Each remaining position meets at most $\tau(|G(y)|)$ rows, where $\tau$ counts positive divisors. Fix $\eta>0$ and take
\[
 B=\left\lceil\exp\!\left((r\log2+\eta)\frac{\log N}{\log\log N}\right)\right\rceil .
\]
Uniformly over the interval, $|G(y)|\le (NB+\max_{s\in S}|s|)^r=N^{r+o(1)}$. Wigert's maximal-order bound gives $\max_{G(y)\ne0}\tau(|G(y)|)\le\exp((r\log2+o(1))\log N/\log\log N)<B-r$ for large $N$. Double counting the incidences of each subfamily of rows gives Hall's condition. Let $\eta$ decrease to zero.

The same upper estimate works for all solutions of $f(m)\equiv0\bmod Q_N$ for any fixed nonconstant integer polynomial $f$ of degree $r$. Indeed $d\mid m+y$ implies $d\mid f(-y)$; remove the at most $r$ integer zeros and apply the preceding count with $|f(-y)|=O_f((1+NB)^r)$. If $f$ has two distinct integer roots $a,b$, every two-label start with these labels belongs to this polynomial family. The entire two-sided bound and the transference estimate therefore hold for that family too. It can be strictly larger than the two-label family. For instance $m=4$ solves $m(m-2)\equiv0\bmod8$, although it is neither $0$ nor $2$ modulo $8$.

## Embedding arbitrary finite row systems using two labels

Choose distinct $a,b\in S$ and put $\Delta=b-a$. Given a finite nonempty set of rows $D$, put $P=\operatorname{lcm}(D)\ge2$. Fix a starting point $z$ and a width $H$ for the original rows. We will realize its complete incidence pattern on the rows $Ld$ at a two-label starting point. Choose a prime $u>\max(P,|\Delta|)$ and $1\le j\le P$ satisfying
\[
 j\equiv\Delta-uz\pmod P .
\]
Choose $v>|b|+1$ by the Chinese remainder theorem with
\[
 vj\equiv-\Delta\pmod u,\qquad v\equiv-1\pmod P.
\]
Here $j$ is nonzero modulo $u$. Then $L=uv$ is coprime to $P$, the factors $u,v$ are coprime, and $A=b+vj$ satisfies
\[
 0<A<L,\qquad A\equiv a\pmod u,\quad A\equiv b\pmod v,
 \quad A+Lz\equiv a\pmod P .
\]
For any $N\ge L\max D$, choose $m$ equal to $a$ at the maximal prime powers above every prime dividing $uP$ and equal to $b$ above every prime dividing $v$. Assign either label elsewhere. This gives $m\equiv A\bmod L$ and $m\equiv a\bmod P$. Any position in $1,\ldots,LH$ used by a row $Ld$ must now be of the form $y=Lk-A$, $1\le k\le H$, and
\[
 Ld\mid m+(Lk-A)\ \Longleftrightarrow\
 d\mid z+k .
\]
Indeed, $(m-A)/L\equiv z\bmod P$ since $L$ is invertible modulo $P$. This gives an exact isomorphism of row neighborhoods, including positions shared by multiple rows. The construction allows arbitrary common prime factors of $P$ and $b-a$. In particular it covers nonsquarefree rows and local components on which the two labels coincide.

The allowable $v$ form one residue class modulo $uP$, so the available $L$ have spacing $u^2P$. For fixed $a,b$ choose $u\ll_{a,b} P$ by Bertrand's postulate. For $D=\{1,\ldots,n\}$ and $n=\lfloor(\log N)/4\rfloor$, the prime number theorem gives $P=\exp((1+o(1))n)$ and $u^2P\le N^{3/4+o(1)}=o(N/n)$. Choose the largest admissible $L\le N/n$; then $Ln/N\to1$. Choose an unrestricted start $z$ failing at width $H=F(n)-1$. The embedding yields failure at width $L(F(n)-1)$ and hence the finite transference estimate since $F(n)\ge n$. The displayed lower bound follows from Chen and Korsky, Theorem 1.3.

For a pair $S=\{a,b\}$, the allowed classes have the alternative description $m\equiv a+(b-a)e\bmod Q_N$ with $e^2\equiv e\bmod Q_N$. Choose $e=0$ or $1$ separately on each maximal prime-power component. Either choice is valid on a component where the labels coincide.

## A uniform bound when the labels vary with the cutoff

Fix $\eta\in(0,1)$ and an integer $r\ge2$. At every sufficiently large $N$, take any $r$ distinct integer labels $S_N$ with $|s|\le N^{1-\eta}$. The two-sided bounds above hold uniformly over $S_N$, with the same leading constants. For every fixed $0<t<\min(\eta,1/3)$ and $n=\lfloor t\log N\rfloor$ one has
\[
 \frac{W_{S_N}(N)}N \ge (1-o(1))\,\frac{F(n)}n.
\]

The upper estimate remains uniform because every nonzero product at a position $y\le NB$ has absolute value at most $(NB+N^{1-\eta})^r$. For the lower estimate choose two distinct labels $a,b\in S_N$. Put $\Delta=b-a$ and $P=\operatorname{lcm}(1,\ldots,n)=N^{t+o(1)}$. Choose a prime $P<u\le2P$ with $u\nmid\Delta$. This is possible uniformly: the nonzero integer $\Delta$ has at most $\log(2N)/\log P=O_t(1)$ distinct prime factors larger than $P$, whereas the number of primes in $(P,2P]$ tends to infinity. The proof of the embedding uses only $u\nmid\Delta$ and $u>P$.

For the unrestricted bad shift $z$, use the same congruences for $j,v$ as in the embedding. The possible $L=uv$ have spacing $u^2P=N^{3t+o(1)}=o(N/n)$. Choose the largest feasible $L\le N/n$ in that progression before imposing the lower bound on $v$. Then $Ln/N\to1$ uniformly and $v=L/u=N^{1-t+o(1)}>|b|+1$, since $t<\eta$. Thus $A=b+vj$ lies strictly between 0 and $L$ as required. The original row neighborhoods are reproduced exactly, even for primes dividing the changing difference $\Delta$. Taking $n$ proportional to $\log N$ preserves the lower-bound coefficient $\tfrac12\log2$.

There is also a uniform singleton estimate in the same height range. Put $T_N=\max_{1\le x\le2N}\tau(x)=N^{o(1)}$. For $0<c\le N^{1-\eta}$, one has $cT_N\le N$ at all sufficiently large $N$. Use the model start $c$, which has exactly the incidences of every permitted translate. Give each row $d>c$ the integer $d$. Reserve the tail from $N+1$ through $N+cT_N$ for the smaller rows. Every $d\le c$ has at least $T_N$ multiples in this tail, and each tail integer is incident with at most $T_N$ rows. Double counting every subfamily and applying Hall gives distinct representatives for all the small rows. The total width starting at $c$ is at most $N+c(T_N-1)$. For $c=0$ use the integers $1,\ldots,N$, and for $c<0$ the same targets have width $N+|c|$.

Consequently, uniformly for every integer $|c|\le N^{1-\eta}$,
\[
 1\le \frac{W_{\{c\}}(N)}{N}\le 1+N^{-\eta+o(1)}.
\]
Thus one local label gives asymptotic ratio one whereas every pair of distinct labels in the very same height range gives a divergent worst ratio. The earlier $N+O_c(1)$ estimate is sharper when the label is fixed.

## Sources and scope

The unrestricted lower bound is from Kaizhe Chen and Samuel Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Theorem 1.3, [arXiv:2607.26450](https://arxiv.org/abs/2607.26450). For the divisor estimate see Wigert's maximal-order theorem for the divisor function. The proof above extends the worker's [idempotent case](IdempotentMatching.md). These are written proofs. The unrestricted exponent-one question remains open.
