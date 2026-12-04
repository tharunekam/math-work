# Verification of wide-window bin moments

The recurrence in `wide_bin_moments.py` computes the first two moments of a valid upper weight for every edge-aligned bin when $D=2^l<W=2^w<2^s=B$. The candidate center $-x$ covers as many tested sites as there are allowed residuals in $[x,x+W)$. A bin uses $jD\le x<(j+1)D$; adjoining its right endpoint for the bound may increase the answer. The audit covers this origin and the endpoint bound used in the height-seven calculations.

## Adjacent high blocks, including carries across $B$

The high cost of $q\ge0$ in a $W$-block is $C(q)=\lfloor q/2^n\rfloor+\operatorname{wt}(q\bmod 2^n)$, $n=s-w\ge1$. At total count budget $m$, every cost above $m$ gives the empty ball and may be identified with $m+1$. There is exactly one relevant negative-to-nonnegative edge, with costs $(m+1,0)$.

Write $q=b2^n+r$. For a nonterminal $r$ with $t<n$ trailing ones, the bit immediately above them is zero. If the remaining $n-t-1$ higher bits have $u$ ones, the adjacent costs are $(b+u+t,b+u+1)$ with multiplicity $\binom{n-t-1}{u}$. Terms with $u>m-b$ have both costs above budget. At the all-ones $r$, the next quotient increments the copy count of $B$ and clears every lower bit, giving $(b+n,b+1)$ once. No $b>m$ is needed. These exhaust the pairs in `high_pairs` after discarding pairs of two empty balls.

## Signed changes and the second moment

Within a $W$-block at adjacent costs $a,b$, let $F(x)$ be the number of residuals in the translated test window. Increasing $x$ by one removes a low word from the old Hamming ball and inserts that same low word from the new ball. The two balls are nested, so all changes have the same weak sign across the *entire* $W$-block. The maximum on a closed $D$-subinterval therefore occurs at an endpoint.

For the $j$-th such subinterval let $u=\operatorname{wt}(j)$ in the $w-l$ middle bits. The signed change over its $D$ positions is

$$g_j=V(l,m-b-u)-V(l,m-a-u).$$

Define $P_0=0$ and $P_j=\sum_{i<j}g_i$. Set $C=V(w,m-a)$, so the endpoints have occupancies $C+P_j$. For a segment, the auxiliary routine returns its total change $G$, the sum $F$ of prefix changes before each member, and the sum $E$ of the squares of those prefixes. A one-member segment has prefix zero. Concatenating two equal-length halves of length $L$ gives

$$G=G_1+G_2,\qquad F=F_1+F_2+LG_1,\qquad E=E_1+E_2+2G_1F_2+LG_1^2.$$

In the second half the leading middle bit raises $u$ by one. When $u>m-\min(a,b)$ both balls are empty for that whole subtree, giving three zeros. In a decreasing or constant block the left endpoints give the maxima. In an increasing block the right endpoints give them, which replaces $P_0$ by $P_{2^{w-l}}=G$ in the two sums. The adjustment is $F\gets F+G$, $E\gets E+G^2$. The full moments relative to the original height $C$ are $2^{w-l}C+F$ and $2^{w-l}C^2+2CF+E$. This verifies the signed terms and the handling of a crossing at the final endpoint.

## Integer Cauchy gate

Let $b_j$ be each endpoint upper weight and $t_j$ the actual number of centers in its bin. The positive in-bin distances are less than $D$, and the archived two-pairs-per-distance result gives $\sum_j\binom{t_j}{2}\le2\,\mathrm{bad}$. Then $y_j=\max(t_j-1,0)$ satisfies $\sum_j y_j^2\le4\,\mathrm{bad}$. If $M_1=\sum_j b_j$ and $M_2=\sum_j b_j^2$, the integer coverage is bounded above by $M_1+\lfloor\sqrt{4\,\mathrm{bad}\,M_2}\rfloor$ by Cauchy–Schwarz. This uses the positive excess for unoccupied bins and needs only upper bounds on both moments.

The separate replay `python3 audit_wide_bins.py` directly enumerated 72 high-cost pair histograms, 3,892 one-block moment recurrences, 1,155 full integer window configurations, and 3,888 finite occupancy cases. All passed. The closed-endpoint bound was strictly larger than the attained half-open maximum in at least one bin in 826 of the full configurations. Recomputing the stored wide-window height-seven rows reproduced their integer gates. For example $s=36,l=22,w=23,m=6$ has zero exceptional differences and $M_1=7{,}828{,}176<8{,}388{,}608=W$. That example verifies the aligned-window obstruction. Its stated room also uses the separately supplied corridor inputs.

The audited implementation SHA-256 is `0aba1c7240e4c4ac8c7e0fcad4fe9ec24a419d9cef90452233a43cdf8b81f107`. This is an integer and mathematical audit. No Lean result is asserted for these moment formulas.
