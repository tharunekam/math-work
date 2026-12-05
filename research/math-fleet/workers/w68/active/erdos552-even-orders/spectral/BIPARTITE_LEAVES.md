# An eigenvalue test for the codegree-zero graph

Let $G$ be a simple $k$-regular $C_4$-free graph on $n>0$ vertices. Write $A$ for its adjacency matrix and $L$ for the adjacency matrix of its codegree-zero graph $D$. The latter has degree $r=n-1-k(k-1)$. The bound of one common neighbor for each pair gives
$$
 A^2=(k-1)I+J-L.
$$
Regularity gives $AJ=JA=kJ$, so $A$ commutes with $L$.

## Odd eigenvalue multiplicities

Let $η$ be an eigenvalue of $L$ on the orthogonal complement of the all-ones vector, with multiplicity $m$. If $m$ is odd, then $k-1-η$ is a square in the real number field $K=\mathbb Q(η)$. In particular, if $η$ is an integer and $k-1-η$ fails to be a nonnegative integer square, its multiplicity on this subspace is even.

**Proof.** Over $K$ take the simultaneous solution space $E$ of $Lx=ηx$ and $\sum_i x_i=0$. Scalar extension to the reals preserves matrix rank. Since $L$ is real symmetric, $\dim_K E=m$. Both equations defining $E$ are preserved by $A$. For $B=A|_E$, the adjacency-square identity gives $B^2=δI$ with $δ=k-1-η$. If $δ=0$ the result follows directly. For $m=2h+1$ and $δ\ne0$, taking determinants over $K$ gives
$$
 δ=\left(\frac{\det B}{δ^h}\right)^2.
$$
For integer $η$, $δ$ is an integer and a rational square, hence an integer square.

## Bipartite leaves in the target band

Suppose $D$ is connected and bipartite with positive degree. Both parts have size $n/2$. Write $x$ for their sign vector. Then $Jx=0$ and $Lx=-rx$. The eigenspace of $-r$ is spanned by $x$. Multiplying a $-r$ eigenvector coordinatewise by $x$ produces an $r$ eigenvector, which is constant by connectedness and the maximum principle. It follows that $Ax=θx$. Each coordinate is a sum of exactly $k$ signs, giving $θ\in\mathbb Z$, $θ\equiv k\pmod2$, and $|θ|\le k$. Squaring yields
$$
 θ^2=k-1+r,\qquad n=(k-1)^2+1+θ^2.
$$
In particular $n\equiv2\pmod4$ for all $k$. Each vertex has exactly $a=(k+θ)/2$ neighbors in its own part and $b=(k-θ)/2$ across parts. Every other vertex in its own part has a common neighbor with it, and that common neighbor is unique. Counting two-step walks to distinct vertices in the same part gives $n/2-1=a(a-1)+b(b-1)$.

In the target band $(k+c+1)^2\le n<(k+c+3)^2$, with $k\ge2$, $c\ge0$, the leave is connected by the cut calculation. A bipartite leave then requires
$$
 2(c+2)k+(c+1)^2-2\ \le\ θ^2
    < 2(c+4)k+(c+3)^2-2 .
$$
There are $4(k+c+2)$ orders in the band. For fixed $c$, at most $O_c(\sqrt{k})$ pass this test, even before checking $|θ|\le k$ and $θ\equiv k\pmod2$. For every remaining order, any realization has a nonbipartite leave. The incidence graph of the projective plane over the three-element field realizes $k=4,n=26$. Its order lies in the $c=0$ band, and its leave is $K_{13,13}$ with $θ=-4$. An obstruction that rules out *all* leaves at some order is still needed for H2.

[W103 adjacency-square identity and its applications](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/ADJACENCY_RANK.md)
