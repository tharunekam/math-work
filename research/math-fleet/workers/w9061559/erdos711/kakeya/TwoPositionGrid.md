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

## Every consecutive pair, including multiplicities

Assume $2\le k\le p$ and retain all $k-1$ consecutive edges of each chosen progression. Set
\[
 \Gamma=\{(d,x_d+td): d\in D,\ 0\le t<k-1\}.
\]
Every member maps injectively into $A\times A$ by $(d,x)\mapsto(x,x+d)$. Equality of the ordered pairs first gives the same direction. As $d\ne0$ and the indices are distinct modulo $p$, it then gives the same index. Consequently $|\Gamma|=(k-1)|D|$. The preceding bound applies to this entire graph at once:
\[
 \sum_{d\in D}\#\{t<k-1:Q(d,x_d+td)=0\}\le r|A|.
\]
An analogous formula for unequal lengths replaces $k-1$ by the number of edges retained in each row, provided that the starting indices within a row are distinct modulo $p$.

More strongly, let $\operatorname{mult}_{z}Q$ denote the least total degree of a nonzero term of $Q(z+T)$; it is zero where $Q(z)\ne0$. The invertible linear change of variables preserves this order. Then
\[
 \sum_{z\in\Gamma}\operatorname{mult}_z Q
 \le \sum_{u,v\in A}\operatorname{mult}_{(u,v)}P
 \le r|A|.
\]
To prove the last inequality, write $P(U,V)=\sum_{i=0}^s c_i(U)V^i$ with $c_s\ne0$. For a fixed $u$ let $m_u$ be the minimum order of vanishing at $u$ of the nonzero coefficients $c_i$. Divide by $(U-u)^{m_u}$ to obtain $P_u$ with $P_u(u,V)$ a nonzero univariate polynomial of degree at most $s$. For every $v$, the multiplicity of $P$ is $m_u$ plus that of $P_u$, and the latter is at most the root multiplicity of $v$ in $P_u(u,V)$. This follows by restricting the translated polynomial to the vertical line. Hence the sum on the $u$-fiber is at most $|A|m_u+s$. The sum of $m_u$ over $u\in A$ is at most $\deg c_s\le r-s$. Summing proves the claim in every characteristic.

For a deficient family in a block of $kn$ slots with $|D|>b|A|$, the average vanishing multiplicity on $\Gamma$ of any nonconstant degree-$r$ polynomial is strictly less than $r/((k-1)b)$. In particular **no nonzero polynomial of total degree at most $(k-1)b$ can vanish on every adjacent-pair start**. Given a deficient window of $H=knb$ slots, one of its $b$ blocks has this property, simultaneously for every prime $p>\max(n,k-1)$ after reduction. The block is chosen using its integer neighbors, so its choice is independent of $p$. Since $(k-1)b\ge H/(2n)$, this yields a degree restriction at the scale of the whole window, for every split with $k\ge2$.

The multiplicity computation can be replayed by running `node check_grid_multiplicity.js`. It evaluates all Hasse derivatives in order of total degree and compares the resulting sum on every subset grid. The corresponding receipt is `grid-multiplicity-check.json`.

## Finite checks and source

Run `node check_two_position_grid.js` and compare stdout with `two-position-grid-check.json`. The script tests every subset of each field and every nonzero polynomial of degree at most three over $\mathbb F_3$ and two over $\mathbb F_5$. The 972,352 comparisons include 968,176 cases with polynomial degree at least two and only two progression positions available. The general conclusion follows from the written proof. For the classical grid bound see [Thaler, *Proofs, Arguments, and Zero-Knowledge*, §3.4](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf).
