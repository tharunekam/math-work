# Ramsey avoiders and modular substitution arity

At level $k\ge1026$, let $G$ be a finite graph in which both clique numbers are at most $k-1$. Suppose its order is at least $2^{\lfloor(k-2)/2\rfloor}$. The staged Lean theorem states that every presentation of $G$ by recursive substitution from singleton vertices has some quotient with more than
$$
2^{\lfloor(k-2)/80\rfloor}
$$
children. The presentation can use a different symmetric quotient at every node, at any depth. The native corollary applies in particular to every graph of critical order $R(k,k)-1$ with the two forbidden cliques absent. The existence of the classical Ramsey growth limit remains open.

## Integer proof

In a substitution with quotient $Q$, write $r_i,b_i$ for the maximum red and blue clique orders in child $i$, and $r,b$ for the parent maxima. Define $w_i=r_i b_i$ and $W=rb$. Every monochromatic quotient clique $S$ satisfies $\sum_{i\in S}w_i\le W$. For example a red clique of quotient vertices supports a red parent clique of size $\sum_{i\in S} r_i$, and each $b_i\le b$. Consequently the indices with $j w_i>W$ avoid both colors of $K_j$. Their number is strictly smaller than $R(j,j)$.

Suppose a quotient has at most $M$ children, $2M\le j^e$, and $2R(j,j)\le 2^e$. Remove a heaviest child of weight $u$. Every remaining weight satisfies $2w_i\le W$ and $w_i\le W-u$. The children with $j w_i\le W$ contribute at most $W^e/2$ to the $e$th moment by the bound on $M$. The remaining children contribute at most $W^e/2$ using the Ramsey quantile and $2w_i\le W$. Multiplying this combined bound by $W-u$ and adding $u^{e+1}\le uW^e$ gives $\sum_i w_i^{e+1}\le W^{e+1}$. Induction from singletons proves $|G|\le (rb)^{e+1}$ at every depth.

For $a=b_0+3$, put $s=2^a$ and $D=(a+1)s$. The parameter choices $j=s$ and $e=2s+1$ apply whenever $M\le2^D$, since $D+1\le a e$ and $R(s,s)\le4^s$. Every $k\ge1026$ lies between $32D+2$ and $80D+2$ for some $b_0\ge0$; consecutive lower endpoints grow by a factor at most $5/2$ after subtracting two. Then $k-1\le 2^{2a+7}$ and
$$
(4a+14)(2s+2)<16D\le\lfloor(k-2)/2\rfloor.
$$
The substitution bound contradicts the assumed order. Since $\lfloor(k-2)/80\rfloor\le D$, the claimed arity bound follows. At the exact levels $k=32D+2$, a separate statement has denominator $32$.

## Attribution and evidence

Erdős's 1947 first-moment theorem supplies the exponent lower bound for the canonical critical graph. The adapter records the independently pinned coloring formalization in `ErdosFirstMomentSources.md`. Chudnovsky and Seymour's *Excluding paths and antipaths*, §2.4 and §6, develops the related framework of substitution-closed narrow graphs and weighted level-set estimates. Here the finite inequalities use the products of actual clique orders. The comparison is methodological and supports no claim of a new asymptotic result. https://web.math.princeton.edu/~mchudnov/P5CP5.pdf

The 21-module, 69-audit kernel replay was queued for source commit `590e5ee4a76c6e3a8a256899412a5e9b8c65f24a`, run `47558208474`. The independent script `check_width_constants.mjs` reproduced 1,369,040 admissible integer moment comparisons and 1,025 parameter windows. Numerical tests concern the integer estimates. The hosted checker receipt determines formal acceptance of the Lean statements.
