# Energy of odd target sums

Let $T\subseteq\{0,\ldots,N\}$ be finite, with $e$ even and $o$ odd elements, $k=e+o$. Write $r_s$ for the number of ordered representations of $s$ as a sum from $T$ and $d_h$ for the number of pairs of elements of positive difference $h$. For each positive even $h$, let $U_h$ and $V_h$ count its pairs with both elements even and both elements odd, respectively. Set $H=\lfloor N/2\rfloor$.

The following identity recovers the excess odd-sum energy and its nonnegative defect:

$$2\sum_{h>0,\;2\mid h}d_h^2-\sum_{s\text{ odd}}r_s(r_s-2)=2\sum_{h>0,\;2\mid h}(U_h-V_h)^2.$$

Indeed let $c_s$ count representations of odd $s$ as $a+b$ with $a$ even and $b$ odd. Then $r_s=2c_s$. The number $\sum_s c_s(c_s-1)$ counts ordered pairs of distinct mixed representations. On equating their sums, the even coordinates and the odd coordinates move by the same nonzero distance in opposite directions. For each positive even distance $h$, this gives $2U_hV_h$ possibilities, one for each choice of sign. Hence $\sum_{s\text{ odd}}r_s(r_s-2)=8\sum_hU_hV_h$. Since $d_h=U_h+V_h$ for positive even $h$, the identity follows.

The sums of $U_h$ and $V_h$ are $\binom e2$ and $\binom o2$. For every integer $q$, the elementary inequality $(z-q)(z-q-1)\ge0$ on integers gives

$$\sum_{s\text{ odd}}r_s(r_s-2)+(2q+1)(k-1)(e-o) \le 2\sum_{h>0,\;2\mid h}d_h^2+2Hq(q+1).$$

In particular, using $q=0,-1$ adds $(k-1)|e-o|$ to the naive upper comparison between odd-sum energy and even-difference energy. If $H>0$, the strongest member of this family for fixed $e-o$ is reached at $q=\lfloor (e-o)(k-1)/(2H)\rfloor$. The row uses the previously introduced membership, one-hot representation and difference-square variables. Its coefficients are exact integers, with numerical scale one.

The complementary form follows from ordinary additive energy $\sum_s r_s^2=k^2+2\sum_{h>0}d_h^2$, together with $\sum_{s\text{ odd}}r_s=2eo$:

$$\sum_{s\text{ even}}r_s^2-2\sum_{h\text{ odd}}d_h^2=(e-o)^2+2\sum_{h>0,\;2\mid h}(U_h-V_h)^2.$$

Here $(e-o)^2=k^2-2\sum_{s\text{ odd}}r_s$, so the same tangent gives a second linear row in exactly the existing columns. For an actual set, the two forms are equivalent using total additive energy. Both hold without any coverage or multiplicity assumption. The finite relaxation can admit points that fail total energy, since it tests total energy by optimizing an objective.

`ParityEnergyCuts.py` includes both row constructors and a direct exhaustive verification on all 4,096 subsets of $[0,11]$. This supplies a finite parity constraint for future searches. There is no claimed contradiction at cardinality 52 or for the unrestricted Erdős–Turán conjecture.
