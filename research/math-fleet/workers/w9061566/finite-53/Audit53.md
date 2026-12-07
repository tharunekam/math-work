# Independent check of the 53-point upper-band obstruction

Assume $T\subseteq[0,328]$ has 53 points, contains 0 and 1, represents every target through 328, and has at most seven ordered representations of every sum. Set $x_a=1_{a\in T}$, $r_s=\sum_{a+b=s}x_ax_b$, $d_h=\sum_{a=0}^{328-h}x_ax_{a+h}$ for $h>0$, and $e_h=d_h^2$. At each sum choose the actual one-hot variables $z_{s,j}=1_{r_s=j}$. Write $k=53$.

### Domains and linear identities

Membership and site variables belong to $[0,1]$; membership at 0 and 1 is fixed. The sum fibers contain at most $\min(7,s+1,657-s)$ ordered pairs. Low fibers are nonempty. An odd sum has no diagonal, and the involution exchanging summands pairs all its representations. An even sum $2a$ has representation parity exactly $x_a$. In particular $r_0=1,r_1=2,r_2$ is odd. Each positive difference has at most $\min(k,329-h)$ witnesses and its square at most the square of that bound.

The site choices sum to one. Summing the sum fibers gives $k^2$; summing positive-difference fibers gives $k(k-1)/2$. An ordered pair has odd sum precisely when it has odd difference, so $\sum_{s\text{ odd}}r_s=2\sum_{h\text{ odd}}d_h$. For $S_1=\sum ax_a$ and $S_2=\sum a^2 x_a$, direct expansion yields

$$
\sum_s s r_s=2kS_1,\qquad
\sum_s s^2r_s=2kS_2+2S_1^2,\qquad
2\sum_{h>0}h^2d_h=2kS_2-2S_1^2.
$$

The last two identities give the second-moment row with the positive sign for the difference term. Finally, $a+b=c+d$ is equivalent to $a-c=d-b$. Counting its quadruples by their sum and by their signed difference gives $\sum_s r_s^2=k^2+2\sum_{h>0}e_h$.

### Inequalities

* For every integer $j$, $(d_h-j)(d_h-j-1)\ge0$ gives $(2j+1)d_h-e_h\le j(j+1)$.
* A pair containing a known member contributes exactly its other membership indicator, multiplied by 1 on a sum diagonal and by 2 on a strict unordered sum pair. Difference fibers have weight 1. Keeping such terms gives the fixed-pair lower bound.
* For every strict pair of indicators, $x_ax_b\ge x_a+x_b-1$ and $x_ax_b\ge0$, while $x_ax_b\le x_a$ and $x_ax_b\le x_b$. Each bit chooses one of these two valid lower or upper expressions as appropriate. Diagonal products equal $x_a$. The independent replay forms sum pairs by ascending smaller summand and forms positive-difference pairs by ascending lower endpoint. This reproduces the actual bit order.
* For five-vectors $F_a$ with $F_a\cdot F_b\le W_{|a-b|}-t-L_{a+b}+\delta$, sum over $T^2$ and set $G=\sum_{a\in T}F_a$. Using $\lVert G-c\rVert^2\ge0$ gives the row $\sum_sL_s r_s-2\sum_{h>0}W_hd_h+2c\cdot G\le kW_0+(\delta-t)k^2+\lVert c\rVert^2$. Every vector entry and each pair majorant is checked as an integer.
* For $2A_aA_b\le C_{a+b}+V_{|a-b|}+\delta$ and $S=\sum_{a\in T}A_a$, the pair sum gives $2S^2\le\sum C_s r_s+kV_0+2\sum V_hd_h+\delta k^2$. The inequality $4yS-2S^2\le2y^2$ yields the scalar spectral row. The 24 integer witnesses are checked by direct pair evaluation over all 54,285 unordered inputs per table.

### Exact combination

Let $c$ denote the objective coefficients of $-\sum_s r_s^2+2\sum_h e_h$. With $q=10^{26}$, subtract from $qc$ the certificate's signed sum of row coefficient vectors. Equality multipliers may have either sign. Every other row is written $u\cdot x\le b$ and has a nonpositive multiplier $\lambda$, giving $\lambda u\cdot x\ge\lambda b$. Minimize each residual coordinate independently at the two endpoints of its stated box.

| Exact contribution | Numerator |
|---|---:|
| Signed right sides | −166404148376316561963975928283 |
| Minimum of the residual over the boxes | −114104894902444616198194649541 |
| Objective lower bound | −280509043278761178162170577824 |
| Objective forced by the energy identity | −280900000000000000000000000000 |
| Strict separation | 390956721238821837829422176 |

The positive difference contradicts the energy identity. The check uses 4,569 coordinates and 1,517 rows on the submitted bundle. The exact integer implementation in `audit53.py` constructs named variables independently of the generating model. The resulting report is `audit53.json`. The stock Lean result for H4 and the audited native spectral lemma establish separate formal statements; the certificate calculation described here was replayed with Python integers.
