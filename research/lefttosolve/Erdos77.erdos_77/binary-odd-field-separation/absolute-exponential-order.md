# Almost-full fitting rank at an absolute exponential Ramsey order

There exists a sequence of ordinary $(k,k)$-avoiding graphs on $n=2^{(1/64+o(1))k}$ vertices with binary adjacency rank $O(k\log^2 k)$ while *every* fitting matrix over *every* field of odd characteristic or characteristic zero has rank $(1-o(1))n$. Its diagonal is arbitrary. For any fixed $\gamma<1$ one may keep binary rank $O_\gamma(k)$, fitting rank at least $\gamma n$, and the *same* exponential coefficient $1/64$.

## Independent bipartite dot products

Let $a$ left and $c$ right vectors be independent and uniform in $\mathbb F_2^d$. For either prescribed constant bit, if $a+c\le d$, the probability all $ac$ dot products equal that bit is at most $C(a+1)2^{-ac}$ for an absolute $C$. Conditional on left rank $a-j$, each right vector has probability at most $2^{-(a-j)}$ of meeting its list of affine equations. The probability of a rank drop by $j$ is at most
$$ {a\brack j}_2 2^{-dj}\le C2^{-j(d-a+j)}.$$
Indeed the kernel of the random $d$-by-$a$ column array must contain one of the Gaussian-binomially many $j$-spaces; a specified one is in the kernel with probability $2^{-dj}$. Summing over $j$ proves the bound, since the extra exponent is $j(a+c-d)-j^2\le0$. The same upper bound times $1+o(1)$ holds for uniformly sampled distinct nonzero labels on either side in dimension $D$ whenever $k^2/2^D\to0$ and $a,c\le k$. This follows by conditioning the independent labels separately on each side.

## The graph

Take $D=\lfloor k/64\rfloor$, $t=2^D-1$, $b=\lfloor\log_2 k\rfloor$ and $d=D-\lceil5\log_2k\rceil$. Small fixed $k$ are immaterial. Split the $n=bt$ vertices into $b$ layers of size $t$.

Within each layer sample the ordinary binary symplectic graph in dimension $2k$, using independent labels. This construction is due to Pudlák, Rödl and Savický, as cited in the main note. For a selected set of $a$ vertices, $0\le a\le k$, the first-moment Gram estimates there give probability at most $C2^{-\binom a2}$ of any one prescribed color, uniformly in $a,k$.

On each consecutive pair put the full connector $K_D$ from the path note, with independent uniform row and column permutations. For each nonconsecutive pair assign *fresh* independent uniform labels from $\mathbb F_2^d$ to its two layers' vertices and use the Boolean dot product across that pair. All these choices, including the separate consecutive permutations, are independent between unordered pairs of layers and independent of the within-layer graphs.

## Universal rank

Each consecutive block is invertible over every field in which two is nonzero, as is its transpose. After zeroing the nonconsecutive blocks the shifted minor has rank $(b-1)t$, regardless of every actual within-layer block and of every diagonal change. Each removed directed rectangle has at most $2^d$ row types and hence rank at most $2^d$ in every field. Subadditivity gives rank at least $(b-1)t-b^2 2^d=(1-o(1))n$ in all the stated fields at once. Over the binary field the inner diagonal has rank at most $2bk$, the pair rectangles at most $D$ or $d$, with the transposed block costing the same. Thus binary rank is at most $2bk+b(b-1)D=O(k\log^2 k)$. These are deterministic rank inequalities for each realization.

## Excluding every monochromatic k-set

Fix a $k$-set occupying $s_i$ vertices in layer $i$ and fix its intended color. Put $x_i=s_i/k$, $a_i=\min(s_i,\lfloor d/2\rfloor)$, $u_i=a_i/k$, $\delta=\lfloor d/2\rfloor/k=1/128-o(1)$. A monochromatic set satisfies all its within-layer constraints and must be monochromatic between chosen subcollections of $a_i$ and $a_j$ vertices on every interlayer pair. The preceding affine count applies since $a_i+a_j\le d\le D$. By independence, the probability is at most
$$ 2^{-\sum_i\binom{s_i}{2}-\sum_{i<j}a_i a_j+O(b^2\log(k+1))}.$$
Each without-replacement factor is at most two for large $k$. The constants are uniform across all occupancy lists, including empty layers.

The cost exponent divided by $k^2$, before the negligible $O(k+b^2\log k)$ loss, is
$$T=\tfrac12\left(\sum_i x_i^2-\sum_i u_i^2+\left(\sum_i u_i\right)^2\right).$$
If $\sum_i x_i^2\ge9/256$, then $T\ge9/512$. Otherwise use
$$\sum_i u_i\ge\sum_i {\delta x_i\over\delta+x_i}\ge{\delta\over\delta+\sum_i x_i^2}.$$
The first inequality is pointwise. For the second, apply Cauchy–Schwarz to $\sum_{x_i>0}x_i^2/[x_i(\delta+x_i)]$ and use $\sum x_i=1$. Hence $\sum_i u_i\ge2/11-o(1)$ and $T\ge2/121-o(1)$. Both $9/512$ and $2/121$ strictly exceed $1/64$. As $\binom nk\le n^k=2^{(1/64+o(1))k^2}$, a union bound over the choices and both colors tends to zero. There is therefore a realization of the stated order and ranks with no monochromatic $k$-clique.

For a fixed $\gamma<1$, instead fix $b$ with $1-1/b>\gamma$. The counting constants still work, the binary rank becomes $O_b(k)$, and the nonconsecutive rank loss divided by $n$ vanishes. More generally $b$ may tend to infinity arbitrarily slowly, so the multiplier $\log^2 k$ in the nearly full-rank result can be replaced by any prescribed function tending to infinity, by taking $b$ sufficiently slowly. The true diagonal Ramsey limiting value is unaffected by these existence bounds.
