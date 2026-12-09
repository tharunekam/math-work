# Two rounds of exponential extraction in a square

Let $C$ be the minimum perfect-matching cost in a $k$-by-$k$ matrix of independent unit exponentials. The following exact decomposition groups configurations by column-minimum collisions and by the zero edges revealed in a second round. Throughout $w=(1-z/k)^{-1}$. For complex $z$ the identities below hold at least on $|z|<k$, where the known matching MGF is finite.

Subtract each column's minimum and write $S$ for their sum. The minimizing rows $L_1,\ldots,L_k$ are independent uniform labels, independent of $S\sim\operatorname{Gamma}(k,\mathrm{rate}\ k)$. Conditional on those labels, the $k$ designated cells are zero and every other residual entry is an independent unit exponential. Suppose $r$ rows occur among the labels and $d=k-r$ rows are empty. Let $c_1,\ldots,c_r$ be the sizes of the occupied rows' column groups.

In each empty row, subtract its minimum. This row has $k$ independent exponentials conditional on the column labels. Its minimizing column is uniform on the $k$ columns. Conditional on the first labels, these new column choices are mutually independent. They are independent of the subtracted sum $T\sim\operatorname{Gamma}(d,\mathrm{rate}\ k)$ (take $T=0$ when $d=0$). Given both sets of labels, all entries outside the resulting zero graph $G$ remain independent unit exponentials. Every perfect matching uses every column and every row exactly once. Thus $C=S+T+R_G$, where $R_G$ is the optimum of this last residual matrix. Conditional on the labels, $S,T,R_G$ are independent. Consequently
$$
 E e^{zC}=w^k E_G\!\left[w^d E(e^{zR_G}\mid G,\text{labels})\right].
$$
The graph may be viewed with its original and added edges marked, to retain $d$. This law follows from ordinary exponential order statistics and does not require a positivity hypothesis about cumulants.

## The contribution that is fully resolved in two rounds

Each empty row now has exactly one zero edge, and each occupied row's zero edges are precisely its original group of columns. A perfect zero matching exists exactly when the $d$ empty rows choose distinct columns and the remaining $r$ columns include one in each occupied row's group. Conditional on the first labels, the probability is
$$
 \Pr(R_G=0\mid L_1,\ldots,L_k)=\frac{d!\prod_{a=1}^r c_a}{k^d}.
$$
Indeed, first choose the surviving column in each group, then biject the empty rows to the other $d$ columns. When this fails, $R_G>0$ almost surely because the positive edges have continuous strictly positive costs.

Summing over the first uniform labels yields
$$
 \Pr(k-r=d,\ R_G=0)
 = \frac{k!}{k^k}\binom{k}{d}\left(\frac{k-d}{k}\right)^d,\qquad 0\le d\le k-1.
$$
For the count, choose the $r$ occupied rows. The sum of $\prod_a c_a$ over surjections onto those rows is $k!\,[x^k](xe^x)^r=k!r^d/d!$. This follows by summing $c x^c/c!$ over the positive size $c$ of each labeled group. Multiplication by $d!/k^{k+d}$ gives the claimed probability. In particular the exact successful contribution is
$$
 A_k(z)=E[e^{zC};R_G=0]
 =\frac{k!}{k^k}w^k\sum_{d=0}^{k-1}\binom{k}{d}
       \left(\frac{(k-d)w}{k}\right)^d.
$$

This group alone cannot dominate all remaining patterns throughout the disk. The square terminal calculation gives $Ee^{zC}\sim(k!/k^k)w^{2k-1}$ as real $z\uparrow k$. The corresponding ratio $A_k(z)/Ee^{zC}$ tends to $k^{2-k}$, less than $1/2$ for $k\ge3$. At $z=0$ the exact probability of success is $27744/78125<1/2$ already at $k=5$. More generally it tends to zero. Indeed $d$ is the number of empty boxes in the occupancy experiment, with $Ed=k(1-1/k)^k\ge k/4$ for $k\ge2$. The empty-row indicators have nonpositive pairwise covariance, since $(1-2/k)^k\le(1-1/k)^{2k}$. Thus $\operatorname{Var}(d)\le k$. Chebyshev bounds $\Pr(d<k/8)\le64/k$. Conditional on $d$, distinct second-round columns have probability at most $\exp[-d(d-1)/(2k)]$. This tends uniformly to zero for $d\ge k/8$ as $k\to\infty$. All these failures concern domination by the selected group.

## Why a third independent gamma factor needs a different argument

After both rounds each row and column has a zero. If the zero graph has matching deficiency, a *minimum* cover must combine both rows and columns. Let $A,B$ be its row and column sets, with deficiency $h=k-|A|-|B|>0$. In a fixed permutation, the number of uncovered entries it uses equals $h$ plus the number of doubly covered entries it uses. Conditional on the zero graph, the minimum $t$ of the uncovered cells is exponential, independent of its location and the other uncovered excesses. With those excesses and all other entries fixed, subtracting $ht$ from the optimum leaves a minimum of affine functions in $t$ whose slopes are the numbers of doubly covered edges. It is nondecreasing in $t$. It can increase strictly, so this step does not generally give an independent added exponential.

An exact example uses $k=5$, column-minimum row labels $(1,1,1,1,2)$, and second-round column choices $(1,1,2)$ in rows 3, 4, 5 respectively. The minimum cover is taken to be rows $\{1,2\}$ and columns $\{1,2\}$. It covers all zeros and has size four, attained by the size-four zero matching $(1,3),(2,5),(3,1),(5,2)$. With $H=100$, take the residual cost matrix
$$
 \begin{pmatrix}
 0&0&0&0&H\\
 H&1&H&H&0\\
 0&H&H&H&H\\
 0&H&H&H&1\\
 H&0&H&2&H
 \end{pmatrix}.
$$
The only permutation using exclusively entries less than $H$ is $(3,2,1,5,4)$, in row order. Row 3 forces column 1 and row 4 then forces column 5. Row 2 forces column 2, leaving columns 3 and 4 for rows 1 and 5. Thus the optimum uses the doubly covered cell $(2,2)$ and two uncovered cells. The unique least uncovered cell is $(4,5)$, with value $t=1$. Holding all uncovered excesses and all covered entries fixed, the optimum at $t$ near 1 is $2+2t$. After removing $ht=t$ it is $2+t$. The same strict dependence persists for an open set of positive costs and of excesses with this minimizing location. That set has positive probability under independent exponential residuals. Because the residual is nondecreasing for every configuration and strictly increasing on such an event, its conditional distribution genuinely varies with $t$ (for example compare expectations of a bounded strictly increasing function). The first two independent extractions therefore do not iterate via this mixed-cover rule.

The two-round law and the obstruction are mathematical reductions. They leave the other zero graphs and the full zero-free disk for balanced dimensions unresolved.
