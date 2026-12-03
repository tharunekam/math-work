# A dimension-independent top Betti bound for cyclic sum hypertrees

Let N be a prime, choose an integer k with $2\le k<N$, and take a k-element subset A of the cyclic group of order N. Consider the sum complex with complete (k-2)-skeleton whose top faces are those k-subsets with sum in A. Its number of top simplices is $f=\binom{N-1}{k-1}$; the complex is rational-acyclic. For every field F,
$$
\frac{\dim H_{k-1}(X_{A,k};\mathbb F)}{f}
\ \le\ (1-1/k)^k \ <\ 1/e .
$$
In particular a pair of these complexes cannot give the normalized-rank obstruction in SIMPLICIAL-TRANSFER.md, in any dimensions or characteristics.

In characteristic N the homology in question is zero by Meshulam's Theorem 1.2. Otherwise extend scalars to contain a primitive Nth root of unity. Let the N row vectors indexed by b be $v_b=(\omega^{ba})_{a\in A}$. Their span has dimension k because they form k columns of the full invertible Fourier matrix. The vectors $v_{b+c}$ are obtained from the $v_b$ by one common invertible diagonal map for each c. Hence translations act transitively on this row matroid. Meshulam's Theorem 1.1 gives
$$
\frac{\operatorname{rank}_{\mathbb F}\partial_{k-1}}{f}
=\frac1k\,\mathbb E_B\,\operatorname{rank}\{v_b:b\in B\}
$$
where B is a uniform k-subset of all N indices. This follows because the theorem sums the ranks over the $\binom Nk$ sets and $\binom Nk/N=f/k$.

Fix a row basis. For any set S of rank t, intersect S with every translate of that basis. Each intersection has size at most t. Each element of S occurs in exactly k of the N translates, so $|S|\le Nt/k$. This applies in particular to every rank-t flat. Sample the indices of B successively without replacement. If the first i have rank t they all belong to that rank-t flat, so the conditional chance of an increase at the next draw is at least $(N-Nt/k)/(N-i)\ge 1-t/k$. Averaging, the expected remaining rank deficiency after i+1 draws is at most $1-1/k$ times its previous value. After k draws it is at most $k(1-1/k)^k$. Subtracting expected rank from k in the displayed homology formula proves the assertion.

The Fourier rank identity, the defining-characteristic vanishing, and rational acyclicity of this family are in Roy Meshulam, *Sum complexes and uncertainty numbers*, Theorems 1.1 and 1.2 and following remarks, https://arxiv.org/pdf/1212.3421. The transitive-matroid estimate here is a separate elementary argument. This result does not exclude pairs in which just one factor is a cyclic sum hypertree.
