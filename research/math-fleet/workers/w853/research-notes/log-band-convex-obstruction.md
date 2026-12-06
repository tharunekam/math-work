# The natural vertex and the convex hull of log-band profiles

For each band permutation $f$ of $1,\ldots,n-1$, write $x(f)_d=\log f(d)$. The map
\[
 H(x)=\log\sum_{\sigma\ {\rm derangement}}\exp\!\left(\sum_i x_{|i-\sigma(i)|}\right)
\]
is convex, and $H(x(f))$ is the log of the desired permanent. The following obstruction concerns relaxing this discrete problem to the convex hull of its profiles.

For any fixed $K$, at all sufficiently large orders, removing any $K$ nonidentity vertices from the log-band permutahedron leaves a hull where $x(\mathrm{id})$ fails to minimize $H$. The same conclusion holds on the face where any $K$ bands have been fixed naturally, with the other labels freely permuted.

Let $C_{ij}$ and $F_d$ denote the cofactor and upper-band cofactor sum for the natural distance matrix. The gradient of $H$ at the natural vertex has components $b_d/\operatorname{per}D$, where $b_d=2dF_d$. For each fixed $d$,
\[
 \frac{b_{d+1}}{b_d}=\frac{d+1}{d}(1+O(1/n)).
\]
Here is a direct bound. For fixed deleted row $i$ and adjacent candidate deleted columns $j,j+1$, expansion along the unshared column writes $C_{i,j+1}-C_{i,j}$ as a sum over remaining rows $r$ of second-deletion minors times $D_{rj}-D_{r,j+1}$. Every entry difference has absolute value at most 1. Each second-deletion minor is $O(C_{ij}/n^2)$ uniformly: insert its missing row and column into any surviving matching by splitting an existing edge $(r,c)$ into two new edges. At least $n/4$ choices have both new distances at least $n/8$ for large $n$, since each of the two forbidden strips removes at most $n/4+1$ choices. Each such insertion multiplies weight by at least $(n/8)^2/n=n/64$. The image determines the split row as the preimage of the inserted column and the split column as the image of the inserted row, so these weighted contributions sum without repetitions. The argument applies inside a one-row, one-column deletion since at most two further vertices are unavailable. Consequently the neighboring cofactor ratio is $1+O(1/n)$ uniformly. The analogous row comparison follows by symmetry. Connecting any two cofactor positions in at most $2n$ steps bounds their ratio above by an absolute constant. All sufficiently large orders have positive cofactors.

On moving from band $d$ to $d+1$ the common $n-d-1$ terms therefore change by total $O(F_d/n)$, and the single dropped term costs $O(F_d/(n-d))$. This proves the displayed ratio for fixed $d$. In particular $b_{d+1}>b_d$ eventually.

The directional derivative from the natural vertex toward the vertex swapping distances $d$ and $d+1$ is
\[
 {b_d-b_{d+1}\over\operatorname{per} D}\log((d+1)/d)<0 .
\]
Choose $K+1$ disjoint fixed pairs $(1,2),(3,4),\ldots,(2K+1,2K+2)$. Each corresponding segment leads immediately to lower values of the convex objective at large $n$. At least one of these other vertices survives the removal of any $K$ vertices, and at least one pair avoids any $K$ frozen positions. This proves both assertions. It is compatible with eventual strict minimality of the natural vertex among the actual discrete band permutations.

At any specific face consisting of fixed assignments and free permutations, a completion $g$ minimizes this convex relaxation if and only if its exact band marginals are ordered oppositely to its assigned log weights on the free positions. Necessity follows from directional derivatives toward each transposition; sufficiency follows from the rearrangement inequality applied to the gradient, then convexity. This is a finite criterion and can be verified from exact integer cofactors whenever the reference completion is integral.
