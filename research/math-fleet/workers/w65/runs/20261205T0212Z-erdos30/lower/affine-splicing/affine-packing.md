# Two affine pieces lose linearly many marks under square doubling

Write $H(m)=h(m^2)$, and call a finite integer set a ruler if its positive pairwise distances are distinct. For integer sets this is equivalent to the additive Sidon condition, including doubles. The official R3 asks whether $|H(2m)-2H(m)|\le m^\delta$ eventually for every $\delta>0$.

**Theorem.** Let each of two integer sets lie in an interval of $N=m^2$ integer sites. Apply a separate nonconstant affine map to each, requiring only that each image is integral. If their union is a ruler in an interval of $4N$ sites, its cardinality is at most $\sqrt2\,m+O(\sqrt m)$. The implicit constant is absolute, even for scales chosen as functions of $m$. Translations, reflections, contractions, and discarding marks before mapping are allowed.

For $m=2^j$, $j\ge1$, the checked Bose construction gives $H(m)\ge m$ and $H(2m)\ge2m$. Consequently at least $(2-\sqrt2)m-O(\sqrt m)$ marks are lost by a splice of two optimal small rulers, or must be removed from any optimal large ruler before the rest can be partitioned into affine images of two small rulers. This leaves both unrestricted cardinality inequalities of R3 open. The results apply only to arguments that keep an affine correspondence within each of the two pieces. Bose's lower bound for all prime powers and the individual bound $H(m)\le m+\sqrt m+1$ are in the [checked R3 source, lines 53 and 538](https://github.com/lefttosolve2/open-math-agents/blob/7665f8a124fd4882682304c29038b9806944750d/reductions/Erdos30.erdos_30.R3.lean#L53).

## Simultaneous short-distance bound

Assign marks of any overlap to just one component. For a component of size at least two, subtract its smallest source mark and divide by the gcd of its source distances. This primitive source still fits $N$ sites. All signed output differences are integral. Bézout's identity for the primitive differences makes the effective slope an integer. Write $u,v$ for the two resulting positive absolute slopes, and $a,b$ for the retained cardinalities. A component of size zero or one is covered by the individual ruler bound. Set

$$L=\operatorname{lcm}(u,v),\qquad q_A=L/u,\qquad q_B=L/v,\qquad Q=\max(q_A,q_B).$$

For component $i$ and each residue $r$ modulo $q_i$, form the integer quotient class $C_{ir}=\{(x-r)/q_i:x\equiv r\pmod {q_i}\}$. Each class fits in at most $\lceil N/q_i\rceil$ integer sites. **All positive distances across all the quotient classes are distinct.** A repeated distance $d$ would produce two mark pairs at distance $Ld$ in the output ruler. Distinct classes correspond to distinct pairs, including across components since their images are disjoint.

Fix an integer window width $t\ge1$. For a quotient class $C$ put $w_C(z)=|C\cap[z-t+1,z]|$. If $C$ contains $k$ marks and fits $D$ sites, its window counts occupy at most $D+t-1$ sites, their sum is $tk$, and

$$\sum_z w_C(z)^2=tk+2\sum_{x<y\,\in C}(t-(y-x))_+.$$

By distinctness of all positive quotient distances, summing the right side over classes gives at most $t(a+b)+2\sum_{d=1}^{t-1}(t-d)=t(a+b+t-1)$. Cauchy's inequality lower bounds the left side by the sum of $t^2|C_{ir}|^2/(\lceil N/q_i\rceil+t-1)$. Apply Cauchy's inequality again to the $q_i$ residue classes of each source and use $q_i\lceil N/q_i\rceil\le N+q_i-1$. This proves the finite inequality

$$\boxed{\frac{a^2}{N+q_A t-1}+\frac{b^2}{N+q_B t-1}\le 1+\frac{a+b-1}{t}.} \tag{1}$$

The proof uses only within-component distances. For $Q\le m$ take $t=\lceil m^{3/2}/\sqrt Q\rceil$. Since $a+b=O(m)$ by elementary pair counting in the two sources, multiplication by $N+Qt-1$ gives, uniformly,

$$a^2+b^2\le m^2+O(\sqrt Q\,m^{3/2}).\tag{2}$$

For bounded $Q$, Cauchy's inequality applied to $a+b$ now gives $a+b\le\sqrt2\,m+O(\sqrt m)$.

## Removing the scale restriction

If the smaller piece contains at most $m/3$ marks, the individual ruler bound gives $a+b\le(4/3)m+\sqrt m+1$. When both contain more than $m/3$ marks and $m\ge6$, a primitive source of $k$ marks has span at least $\binom k2\ge m^2/36$, since its positive distances are distinct. Its image spans at most $4m^2-1$. Each positive integral scale is therefore at most $144$, so $Q\le144$ and the bounded-scale proof applies. This proves the theorem.

For a finite illustration, at $m=65536$ the two cases give $a+b\le87638$ or $a+b\le98256$. The latter uses (1) with $Q=144$, $t=2351311$, and $a^2+b^2\ge(a+b)^2/2$. Thus every affine two-piece partition of a $131072$-mark Bose ruler into small square windows must drop at least **32816 marks**. At $m=1048576$ the corresponding guaranteed loss is **592231 marks**.

## Retaining a dense first piece

If $a\ge m-C\sqrt m$ for a fixed $C$, then (2) implies $b=O_C(m^{3/4})$ for bounded relative scales $Q$. With unrestricted scales, the same premise implies $b=O_C(m^{5/6})$. Indeed $u=O_C(1)$ by the span argument, and $v=O(m^2/b^2)$ for $b\ge2$. Since $b=O(m)$, this gives $Q\le\max(u,v)=O_C(m^2/b^2)$. If $b\le m^{5/6}$ there is nothing to prove. Otherwise $Q=O_C(m^{1/3})\le m$ for sufficiently large $m$. By (2),

$$b^2\le O_C(m^{3/2})+O_C(m^{5/2}/b).$$

Multiplying by $b=O(m)$ yields $b^3=O_C(m^{5/2})$. In particular one intact $m$-mark Bose piece allows a sublinear second piece under all fitting affine embeddings.

## Finite replay

Run `python check.py`. The program enumerates normalized global rulers with at least four marks on 15 or 16 sites, all their ordered two-color partitions with two or more marks per color, and all integral scale contractions into respectively four or nine sites. It directly counts each window from its marks, checks the second-moment identity, all cross-class distance collisions, and (1) at every one of five widths. It also evaluates the large examples with integer arithmetic. The small cases are checks of the calculation. The argument above establishes the general theorem.
