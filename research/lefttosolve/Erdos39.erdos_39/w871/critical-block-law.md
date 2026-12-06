# A critical counting bound and the distribution of represented differences

Let $B_j$ be finite Sidon blocks in the integer intervals $[2^j,2^{j+1})$. Assume their internal positive differences are distinct across all blocks, as in the fixed-envelope child of Erdős 39. Write $k_j=|B_j|$. Each represented positive difference $d$ has a unique block index $j(d)$.

The sizes satisfy the necessary bound
$$
\liminf_{j\to\infty}\frac{\sqrt j\,k_j}{2^{j/2}}\le \frac1{\sqrt{\log 2}},
$$
where $\log$ denotes the natural logarithm. At equality the block index of a typical represented difference has a prescribed distribution. For every fixed $1<u<v<2$, $t>0$, modulus $q\ge1$ and residue $b\pmod q$,
$$
\lim_{X\to\infty}
\frac{\#\{1\le d\le tX:d\equiv b\pmod q,\ u\log_2 X\le j(d)\le v\log_2 X\}}{tX}
=\frac{\log(v/u)}{q\log 2}.
$$
Unrepresented differences contribute zero to the count. In particular the set of all represented positive differences has natural density one at equality. No existence at equality is assumed in the first assertion or established by the second. The registered lower bound $2^{j/2}/(j+2)^2$ is below this critical scale.

## A finite inequality

Fix a finite set $I$ of indices, a step $q\ge1$ and a window length $h\ge1$ in grid sites. Translate each block into $[0,L_j)$, where $L_j=2^j$. Inside each residue class modulo $q$, count marks in every window of $h$ consecutive grid sites. Each point belongs to $h$ windows. Two points whose positive difference is $qm$ belong together to $(h-m)_+$ windows. Put
$$
W_{I,q}(h)=\sum_{d:\ j(d)\in I,\ q\mid d}(h-d/q)_+ .
$$
If $M_{jr}$ sites of the supporting interval have residue $r$ and $k_{jr}$ are occupied, the sum of squares of the window occupancies is at least $h^2 k_{jr}^2/(M_{jr}+h-1)$ by Cauchy–Schwarz. Empty grids can be omitted. A second Cauchy–Schwarz over residues, and uniqueness of the differences, give
$$
\sum_{j\in I}\frac{h^2 k_j^2}{L_j+q(h-1)}-h\sum_{j\in I}k_j
\ \le\ 2W_{I,q}(h)\ \le\ h(h-1).
\tag{1}
$$
The upper bound counts at most one pair at each positive grid displacement. The subtracted term removes the diagonal of the square count. [Integer window bound](SidonBounds.md)

## The critical coefficient

Put $n=\log_2 X$, $I_X=\{j:un\le j\le vn\}$, and $h=\lfloor tX/q\rfloor$ for fixed $q,t$. On this range $q(h-1)/2^j=o(1)$ uniformly. The individual Sidon bound $\binom{k_j}{2}<2^j$ gives $k_j=O(2^{j/2}+1)$, so $\sum_{j\in I_X} k_j/h=o(1)$ since $v<2$. For any nonnegative $c$ strictly smaller than the liminf in the statement, eventually $k_j^2/2^j\ge c^2/j$. The harmonic sum on $I_X$ tends to $\log(v/u)$. Dividing (1) by $h^2$ gives $c^2\log(v/u)\le1$. Letting $u\downarrow1$, $v\uparrow2$ proves the bound (a zero liminf already satisfies it).

Suppose now that the liminf equals $1/\sqrt{\log 2}$. The lower limit of $2W_{I_X,q}(h)/h^2$ is at least $P=\log(v/u)/\log2$. Apply the same lower bound on disjoint compact subintervals approaching $(1,u)$ and $(v,2)$. Their limiting lower bounds sum to $1-P$. The total over all indices is at most one after normalization. Hence $2W_{I_X,q}(h)/h^2\to P$. This argument holds for every fixed $q,t$ and keeps the same index set $I_X$ as $t$ varies.

Write $V(h)=\sum_{j(d)\in I_X}(h-d)_+$ in physical units and $V_0^{(q)}(h)$ for its restriction to $q\mid d$. Replacing any real window width by its integer part changes these sums by $O(h+1)$, since each $d$ occurs at most once. Rescaling the grid result at $h=\lfloor tX\rfloor$ gives
$$
 V(h)/X^2\to Pt^2/2,\qquad V_0^{(q)}(h)/X^2\to Pt^2/(2q).
\tag{2}
$$

## All oriented residue classes

Use physical windows $[s,s+h)$ and, for each translated block, let $c_{jr}(s)$ count its marks in that window of residue $r\pmod q$. Put $c_j(s)=\sum_r c_{jr}(s)$. Sum over $j\in I_X$ and all integer starts $s$. Counting diagonal and off-diagonal pairs gives the exact identity
$$
\sum_{j,s,r}(c_{jr}(s)-c_j(s)/q)^2
=(1-1/q)h\sum_{j\in I_X}k_j+2V_0^{(q)}(h)-2V(h)/q=o(X^2).
$$
For adjacent windows compare $\sum_{j,s,r}c_{jr}(s)c_{j,r+b}(s+h)$ with $q^{-1}\sum_{j,s}c_j(s)c_j(s+h)$. Substituting $c_j/q$ plus the deviations cancels the linear terms. Cauchy–Schwarz bounds the error by the preceding $o(X^2)$, since translating $s$ and permuting $r$ preserve its squared norm.

Every counted pair is increasing. A difference $d$ occurs with weight $(h-|d-h|)_+=(2h-d)_+-2(h-d)_+$. Write $V_b(h)$ for the restriction of $V(h)$ to $d\equiv b\pmod q$ and $E_b(h)=V_b(h)-V(h)/q$. The adjacent-window estimate gives $E_b(2h)-2E_b(h)=o(X^2)$ for every fixed limiting ratio $h/X>0$. Iteration at the widths $tX/2,\ldots,tX/2^m$ gives $E_b(tX)=2^m E_b(tX/2^m)+o_m(X^2)$. Rounding contributes $O_m(X+1)$. The elementary bound $|E_b(y)|\le (y+1)^2$ makes the normalized first term $O(t^2 2^{-m})$ in the limit. Letting $m\to\infty$ gives $V_b(tX)/X^2\to Pt^2/(2q)$.

Finally $V_b$ is convex in the real window width; its right derivative counts the qualifying differences up to that width. The two secant slopes at $tX\pm\eta X$, divided by $X$, bound the count divided by $X$. Their limits as $\eta\downarrow0$ are both $Pt/q$. This proves the stated law. Taking $q=1,t=1$ and letting the index interval increase to $(1,2)$ gives density one.

The executable companion checks the finite residue-window and adjacent-window identities on exact, compatible small blocks. It also gives concrete intervals on which proposed counts above the critical coefficient already contradict (1)'s integer refinement. The limiting argument is a mathematical proof. [Replay](critical_block_check.py)
