# A sharper obstruction from consecutive equal-sum labels

Suppose $x_0,\ldots,x_{L-1}$ are distinct points in $\mathbb R^d$ and $\|x_i-x_j\|=\|x_{i+1}-x_{j-1}\|$ whenever $1\le j<i\le L-2$. Then $L\le2d+3$. In particular the nested equalities on eight consecutive sites are impossible in the plane. This strengthens the [triangular matrix argument](hereditary-four-site.md) by one site.

Suppose $L\ge2d+4$ and pass to the first $2d+4$ sites. Write $N=2d+3$ and index a skew-symmetric matrix by $0\le i,j<N$. Its entries are
\[
B_{ij}=\|x_i-x_{j+1}\|^2-\|x_{i+1}-x_j\|^2 .
\]
For $j>i+1$, the hypothesis at the inner pair $j,i+1$ makes this entry zero. For $j=i+1$, the entry is $c_i=\|x_i-x_{i+2}\|^2>0$. Thus the only nonzero entries are on the two first off-diagonals, with positive superdiagonal.

For any vector $w$ in the kernel, the first equation gives $w_1=0$. The successive equations give $c_i w_{i+1}=c_{i-1}w_{i-1}$, so all odd entries vanish and the even entries are positive multiples of $w_0$. Since $N$ is odd this describes a one-dimensional kernel. In particular a nonzero kernel vector has nonzero sum.

Put $g_i=\|x_i\|^2-\|x_{i+1}\|^2$. The $N=2d+3$ vectors $(1,g_i,x_i,x_{i+1})$ in $\mathbb R^{2d+2}$ have a nonzero linear dependence $w$. Its leading coordinate gives $\sum_j w_j=0$. Expanding the distances,
\[
B_{ij}=g_i-g_j-2x_i\cdot x_{j+1}+2x_{i+1}\cdot x_j .
\]
The remaining coordinates in the same dependence therefore give $Bw=0$. This contradicts the kernel description and proves the bound.

The argument uses distinctness and the stated equalities. A general planar set with few distances need not have an ordering satisfying these equalities.
