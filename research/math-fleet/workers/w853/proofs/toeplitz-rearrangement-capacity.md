# A rearrangement bound for every Toeplitz band permutation

Let $n\ge2$, set $D_{ij}=|i-j|$ on $[n]$, and let $A_{ij}=f(|i-j|)$, where $f(0)=0$ and $f(1),\ldots,f(n-1)$ permute $1,\ldots,n-1$. For a nonnegative vector $x$ on $[n]$, place its entries in decreasing order at consecutive integer sites in the order $0,1,-1,2,-2,\ldots$, then translate the full interval of $n$ sites to $[n]$. Denote the resulting vector by $x^*$. The same translation is used for every vector.

For all nonnegative $x,y$,
\[
                 y^{\mathsf T} A x\ \ge\ (y^*)^{\mathsf T}D x^* .
\]
In particular $\operatorname{cap}(A)\ge\operatorname{cap}(D)$ for every order and every permutation. Here capacity means
\[
        \operatorname{cap}(B)=\inf_{x_i>0}
           \frac{\prod_{i=1}^n(Bx)_i}{\prod_{i=1}^n x_i}.
\]

## A finite counting lemma

Let $E,F,S$ be finite sets of integers. Suppose $|E|=a$, $|F|=b$, and $|S|=2h+1$. Let $I_a,I_b$ be the intervals of the first $a,b$ sites in the specified ordering and $J=[-h,h]\cap\mathbb Z$. Then
\[
 \#\{(e,f)\in E\times F:e-f\in S\}
 \ \le\ \#\{(e,f)\in I_a\times I_b:e-f\in J\}.
\]
The empty-set cases are immediate. List $E$ and $-F$ in strictly increasing order. Along every increasing lattice path in the index grid $[0,a-1]\times[0,b-1]$ that steps right or up, the sums of the two listed elements are strictly increasing. A path with $L$ vertices therefore contributes at most $\min(L,2h+1)$ differences in $S$.

Partition the grid into paths. Take the bottom row from left to right, then the remaining part of the right column from bottom to top. Repeat this operation on the rectangle left over. Writing $N=a+b-2$, the path at stage $r$ starts at rank $r$ and ends at rank $N-r$, where rank means the sum of the two grid coordinates. It visits every integer rank between these extremes exactly once, with $0\le r<\min(a,b)$.

For $I_a,-I_b$ the pair sum grows by exactly one at each rank. The midpoint of the smallest and largest possible sums equals the center of $I_a$ minus the center of $I_b$. Each center is either $0$ or $1/2$, so the difference is $0$ or $\pm1/2$. Within every path the attained sums are consecutive integers with that same midpoint. Such an interval is nested with $J$, up to equality of boundaries, since their centers differ by at most half a unit. Consequently that path attains exactly $\min(L,2h+1)$ differences in $J$. Summing the attained bounds proves the lemma.

## From counts to capacities

Extend $x,y$ by zero to the integers. Define $K(d)=n-f(|d|)$ for $|d|<n$ and zero elsewhere. Each nonempty positive superlevel set of $K$ has odd size: it contains zero, and every other distance occurs in opposite pairs. The centered interval of that size is the corresponding superlevel set of $K_0(d)=(n-|d|)_+$. By summing the counting lemma over the superlevel sets of $y,x,K$ (the usual layer-cake identity), one obtains
\[
 \sum_{i,j} y_i x_j K(i-j)
 \ \le\ \sum_{i,j} y_i^* x_j^* K_0(i-j).
\]
Subtract both sides from $n(\sum_i y_i)(\sum_j x_j)$ to obtain the claimed bilinear inequality. This is a finite discrete Riesz rearrangement argument.

For fixed positive $x$, the infimum of $y^{\mathsf T} Bx/n$ over positive $y$ of product one equals the geometric mean of the row sums $(Bx)_i$, by AM--GM. Each matrix under consideration has positive row sums at positive $x$. Homogeneity now gives
\[
 \operatorname{cap}(B)^{1/n}
   =\inf_{\substack{x_i,y_i>0\\ \prod x_i=\prod y_i=1}}
        \frac{y^{\mathsf T} B x}{n}.
\]
Sorting preserves both products. Apply the bilinear inequality and take infima to get the capacity comparison.

The conclusion controls the matrix-scaling lower bound for the permanent, including the universal inequality $\operatorname{per}(B)\ge(n!/n^n)\operatorname{cap}(B)$. Capacity alone does not compare the two actual permanents, since their factors above that lower bound can differ. This note proves the relaxation; the original A085807 minimization remains open.

Sources: Z.-W. Sun, https://oeis.org/A085807 . For discrete rearrangements in a wider setting, see A. R. Pruss, https://www.numdam.org/item/AIHPB_1997__33_1_83_0/ . The counting argument above is self-contained.
