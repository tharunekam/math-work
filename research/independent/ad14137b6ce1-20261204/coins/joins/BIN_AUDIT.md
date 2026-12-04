# Dyadic bin histogram for finite corridor gates

For $m=h-1$, $0\le w\le l<s$, let $W=2^w$, $D=2^l$, and $B=2^s$ in normalized units. An allowed residual integer $e\ge0$ has cost $\lfloor e/B\rfloor+\operatorname{wt}(e\bmod B)\le m$. Write $V(k,t)=\sum_{i=0}^{\min(k,t)}\binom ki$, with value zero for $t<0$.

A candidate center at $-x$ covers the residuals in $[x,x+W-1]$. At a width-$W$ block the admissible low words form a Hamming ball. The moving window takes a suffix of one ball and the complementary prefix of the next one. Those balls are nested, so coverage is bounded by the larger of the two complete-ball sizes. The same argument covers negative starts by using an empty ball for each negative high quotient.

On a bin between adjacent multiples $jD$ and $(j+1)D$, allowing either endpoint for an upper bound, the smallest high cost of all encountered width-$W$ blocks occurs at one of the two endpoints. Between consecutive bin endpoints the $l-w$ intermediate bits only increase the cost relative to its left endpoint. The two relevant endpoint costs are

$$C(j)=\lfloor j/2^{s-l}\rfloor+\operatorname{wt}(j\bmod 2^{s-l}),\qquad C(j+1).$$

Use $C(-1)=\infty$ for the leftmost relevant bin. The even endpoint attains the smaller cost. From even to odd the cost rises by one. From odd to even a trailing one disappears, so the cost cannot rise. The wrap from low word $2^{s-l}-1$ to the next copy of $B$ also cannot raise cost since $s-l\ge1$. Every nonnegative even endpoint occurs on exactly two edges, including the edge from $-1$ to zero. There are $V(s-l-1,c)$ even endpoints of cost exactly $c$, since their free bits contribute a weight $i\le c$ and the copy count must be $c-i$. Consequently an upper histogram assigns weight $V(w,m-c)$ to $2V(s-l-1,c)$ bins for each $0\le c\le m$. Equal positive weights from different costs have their multiplicities added. This dominates every increasing price objective used by the integer dual.

The origin matters. In the center-coordinate reference sweep, shift zero yields reflected bins of the form $(jD,(j+1)D]$. Shift $D-1$ gives $[jD,(j+1)D)$. Both lie between the same enclosing endpoints. For shift $D/2$ the formula can fail. At $s=5,m=2,l=w=4$, shift eight gives weights $11,8,7,5,1,1$, while the proposed histogram has $11,11,5,5,1,1$. The true count at weight at least seven is three, above the allowed two.

Run `python3 audit_bins.py` to reproduce 2,580 comparisons against the existing center-coordinate event sweep, over all $1\le s\le10$, $0\le m\le5$, $0\le w\le l<s$ and both aligned shift conventions. The upper histogram was strict 2,100 times. The script also tests the half-shift counterexample. The older height-six search permits other widths and shifts and uses its own exact sweep for those.
