# Pivot columns and edit distance in Ramsey graphs

Let a graph on $N$ vertices have no clique or independent set larger than $k$. Let $M$ be a square matrix over **any field**, represented by a product with inner dimension $r$. Mark an unordered pair if either oriented matrix entry differs from the graph's zero or one adjacency entry. With $e$ marked pairs, the checked theorem gives

$$N^2 \le (r+k2^r)(N+2e).$$

All diagonal entries of the matrix are free. At $e=0$ the order satisfies $N\le r+k2^r\le(k+1)2^r$. In particular, if $k>0$ and $N\ge 2^{\lfloor(k-2)/2\rfloor}$, the rank is at least $\lfloor(k-2)/2\rfloor-\lfloor\log_2 k\rfloor-1$.

For positive $m$, nonnegative integer $s$, $2^s\le N$, and $m(r+\lfloor\log_2 k\rfloor+1)\le s$, the power form is

$$N^{2m-1}\le(N+2e)^m.$$

Consequently, when $k=O(\log N)$ and $r=o(\log N)$, a rank-$r$ approximation has $N^{2-o(1)}$ erroneous pairs. The Lean source proves the integer inequalities, including the budget for $m$.

## Proof

1. Gaussian elimination on an ordinary width-$r$ factorization selects at most $r$ actual columns that determine every row on the chosen principal submatrix. The zero-pivot and nonzero-pivot cases are both in the proof.
2. On an error-free vertex subset, every non-pivot row gives a binary signature on those selected columns. Rows with the same signature are identical, so the corresponding vertices form a homogeneous set. Counting the at most $2^r$ classes bounds the subset by $r+k2^r$.
3. In the graph of marked pairs, take a vertex of minimum closed degree and delete its closed neighborhood. The chosen vertices form an independent set. The sum of squares of the deleted block sizes is at most $N+2e$. Integer Cauchy–Schwarz yields an independent set of size at least $N^2/(N+2e)$. The previous agreement bound applies to it.

## Lean and provenance

The eleven modules use Lean 4.33.1 and core imports. The rank hypothesis is an actual scalar dot-product factorization over `Lean.Grind.Field`. Mathlib's `Field.toGrindField` instance supplies this commutative field structure for standard Mathlib fields. The finite host is a symmetric Boolean adjacency function on the listed vertices. On a list with distinct vertices, the recursive pair count visits each unordered pair exactly once.

The stock compiler exited zero on the eleven manifest-pinned modules, covering twenty named axiom audits. Each source, compiler command and original stdout is recorded. To replay from a clean object directory, run `python verify.py` in this directory with stock Lean 4.33.1 on PATH.

For related results, Kotlov and Lovász study the number of distinct neighborhoods of ordinary real adjacency matrices. Kwan, Sah, Sauermann and Sawhney study robust low-rank approximation in Ramsey graphs. The unrestricted normalized Ramsey limit remains open.

- [Kotlov and Lovász, *The rank and size of graphs* (1996)](https://lovasz.web.elte.hu/morepapers/rsize.pdf)
- [Kwan, Sah, Sauermann and Sawhney, *Anticoncentration in Ramsey graphs and a proof of the Erdős–McKay conjecture* (2023)](https://doi.org/10.1017/fmp.2023.17)
