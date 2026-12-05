# Density of the derivative-one obstruction over extension degrees

Fix any odd $d>1$ prime to $3$. For each prime $p\mid d$ let $t_p$ be the multiplicative order of $2\bmod p$. Let $S_d$ be the distinct degrees of irreducible factors of the residual derivative-one polynomial defined in the accompanying criterion. Write $T_d=\{t_p:p\mid d\}$. An even positive integer $n$ is a permutation degree precisely when no member of $T_d$ divides $n$. In these degrees the fiber has four points precisely when no member of $S_d$ divides $n$.

For any finite set $A$ of positive integers, inclusion-exclusion gives the natural density of even $n$ divisible by no member of $A$.

$$D(A)=\sum_{J\subseteq A}\frac{(-1)^{|J|}}{\operatorname{lcm}(\{2\}\cup J)}.$$

Hence the relative density of obstruction among even permutation degrees equals $1-D(T_d\cup S_d)/D(T_d)$.

For every such fixed $d$, this ratio is strictly below one. None of the periods in $T_d\cup S_d$ divides two, because degree two always permits $d$ and has just its four ground-field points. Every $n\equiv2\bmod L$, where $L=\operatorname{lcm}(\{2\}\cup T_d\cup S_d)$, therefore has the same two properties as degree two. If an obstruction occurs at all, it also occurs on a full residue class modulo $L$ and its relative density is positive. The single derivative output cannot exclude all sufficiently large even permutation degrees for any fixed $d$.

The companion script densities.py evaluates the formula with exact rational arithmetic for all 340 fixed exponents in the census. It validates densities by direct residue enumeration when the period is at most 50,000. For $d=11$, the obstruction density among even permutation degrees is $1/3$. For $d=475$, the first obstruction occurs at degree 366 and the corresponding relative density is $1/244$.
