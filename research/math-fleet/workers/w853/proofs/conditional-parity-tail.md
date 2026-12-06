# Conditional tail comparisons after a lower-band perturbation

Consider the symmetric Toeplitz matrix $G_{ij}=g(|i-j|)$, indexed from 0 through $n-1$. Assume $g(0)=0$, $g(d)>0$ at positive distances, and that $g$ is nondecreasing on each of the even and odd positive distances separately. Then the integer-plane reflection argument applies to cofactors of $G$, even if $g$ is not globally increasing. Here $g(0)=0$ belongs to the even subsequence as well. If the profile was specified only up to $n-1$, extend it monotonically on each parity beyond that point; this fixes values at fictitious sign choices for pairs of overhang singletons, while leaving every actual entry unchanged.

Indeed all positive reflected radii $a,b$ at a plane through an integer are integers. For signs $s,t$ the kernel value is $U-stV$, with
\[
 U=(g(a+b)+g(|a-b|))/2,\qquad V=(g(a+b)-g(|a-b|))/2 .
\]
The two distances have the same parity, hence $U\ge V\ge0$. Every paired slot expansion in the W853 reflection lemma therefore works with the same component signs. A radius-zero singleton has $V=0$ and may be assigned either sign. For orbits involving a distinguished slot only existing distances are used: each of its two sign choices is a site in the original interval.

Define $F^g_d=\sum_{i<n-d}\operatorname{per}G_{\widehat i,\widehat{i+d}}$. Fix distances $d<e$ of the same parity with $d+e\ge n$. Couple nested edges with starts of the same parity, so that both reflections in the mixed-band argument pass through lattice sites. More explicitly, for each parity $\epsilon\in\{0,1\}$, let $a_\epsilon,b_\epsilon$ be the numbers of starts of parity $\epsilon$ on the $d,e$ bands. If $b_\epsilon>0$, take the starts $i=\epsilon+2\lfloor a_\epsilon t\rfloor$, $u=\epsilon+2\lfloor b_\epsilon t\rfloor$ for $0\le t<1$. Both grids differ in size by exactly $(e-d)/2$, so the interval with start $i$ is nested in the one with start $u$. If $b_\epsilon=0$ that long-band subsum is zero. The same overhang conditions as for the natural distance imply the short-band cofactor dominates the long-band cofactor. Thus
\[
 {F^g_e\over F^g_d}\le
 \begin{cases}(n-e)/(n-d),&n-d\ \text{even},\\
 (n-e+1)/(n-d+1),&n-d\ \text{odd}.
 \end{cases}
\]
In the odd case the displayed ratio is the larger of the two separate parity ratios (empty subsums cause no difficulty).

Suppose $g(d)=d$ and $g(e)=e$. If $d+e\ge n+1$, or $d+e=n$ and $n-d$ is even, then $eF^g_e\le dF^g_d$. This follows by multiplying the bound and simplifying the quadratic. The band marginals under the $G$-weighted permutation law are $2g(d)F^g_d/\operatorname{per}G$. Consequently an arbitrary rearrangement within a same-parity set of unchanged tail distances satisfying these pairwise thresholds cannot reduce $\operatorname{per}G$. The cut-pairing proof works as well when matched pairs have the allowed parity and threshold. This transfers any independent lower-profile comparison with the natural matrix to the combined permutation. In particular an inner profile consisting of disjoint adjacent swaps preserves monotonicity within the two parities.

## Limits of a local extension

For a half-integer plane even a single adjacent swap can reverse the reflected comparison. Swap $g(1)=2$, $g(2)=1$ and leave all other distances fixed. With row points $-3/2,3/2$ and column points $1/2,7/2$ the permanent is 11. Reflecting the distinguished $1/2$ to $-1/2$ gives permanent 7. For a same-parity swap even an integer plane can fail: take $g(1)=3,g(3)=1$, row points $-2,2$, columns $1,5$. Replacing column 1 by $-1$ changes the permanent from 22 to 10. These fixed-minor examples delimit the reflection lemma; neither is an example against the original band minimum.

Dependencies: W853 upper-half-reflection.md blob 95947ffdb473906af7334dc53f9c36253342f802 and mixed-band-reflection.md blob 2e06a10f9c35f409968475baf3dac10e86c32649.
