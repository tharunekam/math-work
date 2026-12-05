# Finite transport of the pair-sum count through rank gaps

Let $A$ be a nonempty finite integer $B_3$ set with $t$ elements. Let $P=A+A$ use unordered pairs with repetitions allowed and let $r(h)=|P\cap(P-h)|$. Each label in $P$ has a unique representation. The common-vertex argument in SharpUncoloredTripleShift gives $r(h)\le t$ for every nonzero $h$. Indeed, if $h$ is a single-vertex difference, the $t$ records come from common padding. Otherwise no two positive-end pairs of distinct records share an entry: cancellation and triple uniqueness would force a shared vertex in one of the records or equality of records. This alone bounds their number by $t$.

## Regularized strong square bound

Let $I_i$ be any finite family of disjoint intervals of consecutive integers, $g_i=|I_i|\ge1$, $c_i=|P\cap I_i|$. For every integer $H\ge1$,
$$
\sum_i \frac{c_i^2}{g_i+H}\ \le\ \frac{t(t+1)}H+4t.
$$
Partition the integers into adjacent bins of $H$ sites. If $m_B=|B\cap P|$, then $\sum_B m_B^2\le |P|+2(H-1)t$, because an ordered pair of different labels in one bin has distance between $1$ and $H-1$. Each $I_i$ meets at most $2+g_i/H\le 2(g_i+H)/H$ bins. Cauchy on the pieces of $I_i$, followed by $\sum_i |P\cap I_i\cap B|^2\le m_B^2$, proves the assertion, using $|P|=t(t+1)/2$.

An unregularized estimate holds for selected labels. For any union of $m\ge1$ disjoint nonempty integer intervals with total length $L$ and $M$ selected labels belonging to $P$ in that union,
$$
M^2\le3mM+6tL,\qquad M\le3m+\sqrt{6tL}.
$$
Take $H=\lceil L/m\rceil$. At most $2m+L/H\le3m$ bins meet the union. Repeating the preceding square bound with only the selected labels gives a bin-square sum at most $M+2(H-1)t$. Cauchy and $m(H-1)\le L$ complete the argument.

## Normalized gaps

Let $a_1<a_2<\cdots$ be a nonnegative integer $B_3$ sequence and $P_i=|2A\cap[0,a_i]|$. For $r\le i<2r$ use $I_i=(a_i,a_{i+1}]$, $g_i=a_{i+1}-a_i$, $c_i=P_{i+1}-P_i$. Only the first $2r$ vertices can contribute, so we may take $t=2r$. Write $x_i=g_i/r^3$ and $y_i=c_i/r^2$. The strong bound at $H=r$ gives
$$
\sum_{r\le i<2r} \frac{y_i^2}{x_i+1/r^2}\le 12+2/r.
$$
The total added denominator is $1/r$. This inequality also holds after retaining any subset of the gaps.

For $Z_i=y_i/x_i=r c_i/g_i$, let $S=\{i:Z_i>u\}$. The measure that gives weight $x_i$ to $i$ satisfies $\sum_{i\in S}x_i\le 15/u^2$ for $u\ge1$. Indeed $Z_i\le r$. If $1\le u\le r$, then $L=\sum_{S}g_i\le rM/u$, $M=\sum_{S}c_i$. The union estimate gives $M^2\le 3rM+12r^2M/u$, so for $M>0$ one has $L/r^3\le 3/(ru)+12/u^2\le15/u^2$. Consequently, provided $a_{2r}=O(r^3)$, the true unregularized densities have uniformly bounded $L^p(x)$ norms for $1\le p<2$, by integrating their distribution functions. At $p=2$ the regularization above gives the stronger limiting result below.

## Transport via arbitrary common probability kernels

Associate to each gap any probability measure $K_i$ on a fixed compact metric space, including the uniform parameter along a segment between two normalized endpoint observables. Define $\alpha_r=\sum_i x_i K_i$, $\beta_r=\sum_i y_i K_i$. For each continuous test $f$, Cauchy and Jensen give
$$
|\int f\,d\beta_r|^2\le (12+2/r)\int |f|^2\,d(\alpha_r+r^{-2}\sum_i K_i).
$$
The regularizing measure has mass $1/r$. Consequently every simultaneous finite weak limit along $r\to\infty$ has $\beta=h\alpha$ and $\int h^2\,d\alpha\le12$. This follows by continuous density in $L^2(\alpha)$ and the Riesz representation theorem, also valid when $\alpha=0$. Restriction to a moving subset of gaps is allowed. Convex mixtures of shells satisfy the same bound with their maximal regularizing mass. Replacing $r$ by $i\in[r,2r)$ in the two normalizations changes only fixed constants: explicitly $[(c_i/i^2)^2/(g_i/i^3+r/i^3)]\le[(c_i/r^2)^2/(g_i/r^3+r/r^3)]$. These estimates give finite control for joint occupation arguments and apply without a positive lower-density hypothesis. They leave the unrestricted Erdős 41 conclusion open.
