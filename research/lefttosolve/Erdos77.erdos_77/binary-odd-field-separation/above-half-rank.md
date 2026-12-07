# Above half rank with a path of Hadamard incidence blocks

For each fixed $b\ge2$ and $k\to\infty$ there is an ordinary $(k,k)$-avoiding graph on
$n=2^{k/(2b)+O_b(\log k)}$ vertices whose binary adjacency rank is at most $3k+O_b(\log k)$, while every arbitrary-diagonal fit over every odd-characteristic or characteristic-zero field has rank at least $(1-1/b)n$. Thus over all those fields at once the rank fraction can be any fixed number below one, at exponential graph order for that fixed fraction. The larger near-first-moment order and its different rank coefficient are given in the main note.

## The Boolean connector

Let $d\ge2$, $t=2^d-1$, and index a square $0,1$ matrix $K$ by the nonzero binary vectors of length $d$. Set $K_{xy}=x\cdot y\bmod2$. Its binary rank is at most $d$ by the explicit coordinate factorization. For any nonzero $x$ there are $2^{d-1}$ solutions to $x\cdot y=1$. Distinct nonzero $x,x'$ in a binary vector space are linearly independent, so the two equations $x\cdot y=x'\cdot y=1$ have exactly $2^{d-2}$ solutions. The zero label never solves either equation. As an integer matrix this gives
$$KK^{\mathsf T}=2^{d-2}(I+J).$$
Here $J$ is the constant ones matrix of order $t$. Over any field with $2\ne0$, $I+J$ is invertible: if $v+(\sum_i v_i)\mathbf1=0$, summing the coordinates gives $(1+t)\sum_i v_i=0$, and $t+1=2^d$ is invertible. In fact the integer absolute determinant is $2^{((d-2)t+d)/2}$ since $\det(I+J)=t+1$. This is the familiar incidence count for the complement of the binary projective point–hyperplane design.

## The graph and its forced minor

Choose $s=1+\lfloor(k-1)/b\rfloor$. The random binary symplectic construction credited to Pudlák, Rödl and Savický in the main note gives an $(s,s)$-avoider of order $N_s=(1-o(1))(s/e)2^{s/2}$ with binary adjacency rank at most $2s$. Put $d=\lfloor\log_2(N_s+1)\rfloor$ and retain any $t=2^d-1$ of its vertices. Make $b$ layers of this graph with the same label set. Consecutive layers have connector $K$; nonconsecutive layers have no edges between them. Every monochromatic clique occupies at most $s-1$ vertices per layer. Hence both its clique and independence numbers are at most $b(s-1)<k$.

Let $M$ be any fitting matrix over a field in which two is nonzero. It can have any values on its diagonal. More generally the following rank conclusion allows each entire diagonal block to have arbitrary entries. Select the rows from layers $2,\ldots,b$ and the columns from layers $1,\ldots,b-1$, in that order. The selected square matrix is block upper triangular: an entry below the shifted block diagonal joins layers at least two apart. The $b-1$ diagonal blocks are all $K$. Its determinant is therefore $(\det K)^{b-1}\ne0$. This proves the lower bound $(b-1)t=n-t$. Equivalently, the equation on the first layer determines a kernel vector's second layer from its first, and each later equation propagates the determination by invertibility of the connector. For the binary upper bound, the block diagonal has rank at most $2bs$ and each symmetric off-diagonal connector adds at most $2d$. Their total is at most $2bs+2(b-1)d\le3k+O(b\log k)$. The same construction with $b=\lfloor\log_2 k\rfloor$ gives $n=2^{(1+o(1))k/(2\log_2 k)}$, binary rank $O(k)$, and odd-field rank $(1-o(1))n$.

## A denser choice of the other interlayer edges

Fix any two-coloring of the nonconsecutive pairs of layer indices in which every $h$-set contains both colors among its nonconsecutive pairs. A random such coloring exists whenever
$$2\binom bh\,2^{-\binom h2+h-1}<1,$$
since an $h$-set contains at most $h-1$ consecutive pairs. For example $h=\lceil2\log_2 b\rceil+4$ works for large $b$: using $\binom bh\le b^h$ and $h\ge2\log_2b+4$ bounds the displayed quantity by $2^{-h/2}$. For small $b$, $h=b+1$ is always allowed by vacuity.

Use that fixed color between each nonconsecutive pair of layers and the connector as before on consecutive pairs. A monochromatic clique meets at most $h-1$ layers. Thus it suffices to choose $s=1+\lfloor(k-1)/(h-1)\rfloor$. The matrix added on the formerly empty layer pairs is a blow-up of a $b$-by-$b$ zero-one matrix, so it has rank at most $b$ over every field. Subtracting it from an arbitrary fit recovers the block band, proving odd-field rank at least $(b-1)t-b$. Binary rank is at most $2bs+2(b-1)d+b$.

In particular, for fixed desired fraction $\gamma<1$, choose $b$ with $1-1/b>\gamma$. The graph has fitting rank at least $\gamma n$ simultaneously in all nonbinary characteristics and order exponential in $k/\log b$ for large $b$, with binary rank $O_b(k)$. If $b\sim\log_2 k$ the denser template gives $n=2^{(1+o(1))k/(4\log_2\log_2 k)}$ and odd-field rank $(1-o(1))n$, with binary rank $O(k\log k/\log\log k)$. The original sparse template has the better binary bound $O(k)$ in that variable-$b$ regime.

Classical zero forcing and associated minimum-rank bounds use related path propagation principles. Here the off-diagonal zero and one entries are prescribed, the connectors have fixed arithmetic rank across all odd fields, and the principal aim is compatibility with Ramsey avoidance. See the [AIM Minimum Rank–Special Graphs Work Group paper](https://doi.org/10.1016/j.laa.2007.05.036).
