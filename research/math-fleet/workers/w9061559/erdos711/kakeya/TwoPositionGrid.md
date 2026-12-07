# Two positions of a progression suffice for algebraic start graphs

In the modular expansion step of Erdős 711(i), let $p>n$ be prime, $D\subseteq\{1,\ldots,n\}$, and $A\subseteq\mathbb F_p$. Suppose a start $x_d$ is chosen for each $d\in D$ with $x_d,x_d+d\in A$. Additional progression positions may be present. For any nonzero polynomial $Q(D,X)\in\mathbb F_p[D,X]$ of total degree $r$, let $E_Q=\{d\in D:Q(d,x_d)=0\}$. Then
\[
                    |E_Q|\le r|A|.
\]
There is no comparison required between $r$ and the progression length. This sharpens the earlier [curve-incidence estimate](AlgebraicStartGraphs.md), which used all $k$ positions and assumed $r<k$.

## Proof

Send a start point $(d,x)$ to the two successive positions $(u,v)=(x,x+d)$. The coordinate change is invertible with $(d,x)=(v-u,u)$. Consequently $P(U,V)=Q(V-U,U)$ is a nonzero polynomial of total degree $r$. Every $d\in E_Q$ gives an element of $A\times A$ at which $P$ vanishes. Distinct directions give distinct ordered pairs, since their difference is $v-u$ and $p>n$.

For completeness, put $a=|A|$. Choose the largest exponent $s$ of $V$ in $P$, so that its nonzero leading coefficient in $V$ is a polynomial in $U$ of degree at most $r-s$. There are at most $r-s$ values in $A$ where that coefficient vanishes. For each other value the univariate polynomial in $V$ has at most $s$ roots. If $e$ values are exceptional, the number of zeros in the grid is at most $ea+(a-e)s\le ra$. This also covers $A=\varnothing$ and constant nonzero polynomials. This is the two-variable Schwartz–Zippel bound on a finite grid.

The same proof works with any two distinct indices modulo $p$ in place of 0 and 1. If $u=x+t_1d$ and $v=x+t_2d$, then $d=(v-u)/(t_2-t_1)$ and $x=u-t_1d$ reconstruct the original point. The full argument uses ordered pairs, so there is no sign ambiguity.

## Consequences for the open modular child

If the start graph is covered by nonzero polynomials of total degrees $r_1,\ldots,r_M$, then
\[
                       |D|\le |A|\sum_{i=1}^{M}r_i .
\]
Overlaps cause no difficulty. In particular, at a fixed integer power budget $j\ge1$ one may set **$k=2$** throughout for these structured families. For example, take $b=\lfloor n^{1/j}/4\rfloor$ at sufficiently large $n$. Then $(2nb+1)^j\le n^{j+1}$, and the modular expansion conclusion holds for every family admitting a cover of total degree at most $b$. The individual curve degrees may exceed the progression length.

Conversely, if $m=|D|>b|A|$, every nonzero polynomial of degree $r>0$ vanishes at fewer than $rm/b$ of the chosen start points. For integer $r\le b$, evaluation on the start graph is injective on the vector space of polynomials of total degree at most $r$. In fact it stays injective on every subset of more than $r|A|$ points. Its dimension there is exactly $\binom{r+2}{2}$. This is an algebraic constraint on a possible deficient family.

The interval argument applies directly. Take $2nb$ consecutive slots and a Hall-deficient family $D$ among the rows up to $n$. Some block of $2n$ slots contains fewer than $m/b$ positions occupied by the family. Each row has at least two successive multiples in that block. Reduce its first two there modulo any prime $p>n$ and use the residues of all occupied positions for $A$. The conclusions above apply to the resulting starts for every such $p$. Whether every exceptional shift can be ruled out remains open.

## Finite checks and source

Run `node check_two_position_grid.js` and compare stdout with `two-position-grid-check.json`. The script tests every subset of each field and every nonzero polynomial of degree at most three over $\mathbb F_3$ and two over $\mathbb F_5$. The 972,352 comparisons include 968,176 cases with polynomial degree at least two and only two progression positions available. The general conclusion follows from the written proof. For the classical grid bound see [Thaler, *Proofs, Arguments, and Zero-Knowledge*, §3.4](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf).
