# One-period integer escape formulation

Fix a positive period $p$ and its nonzero $p$-bit word $z$. For these fixed inputs, the whole $p$-step companion update is one autonomous integer map $G_{p,z}$. The finite target $A_{p,z}\subset[0,2^p)$ consists of the residues whose ordinary forced boundary violates the black-time law within one period. Both $G$ and membership in $A$ are computable from $p,z$.

The proposed equivalence with Hee-San's two R2 hypotheses is
$$
\forall p,z,n,\quad 0<p,\quad 0<z<2^p
\quad\Longrightarrow\quad
\exists k,\quad G_{p,z}^{\,k}(n)\bmod 2^p\in A_{p,z}.
$$
The proof compares the forced and companion evolutions on each finite interval. Agreement has exactly the same stopping time under both tests. The first $p$ western bits determine every boundary observation in a period. A phase-aligned restart removes the explicit time variable from the iteration.

The residue test alone need not determine the next residue. For $p=z=1$, seeds 0 and 2 have the same initial residue, but their additive period updates have residues 1 and 0. The iteration in the theorem uses the full integer.

The independent census constructed every target for all 2,036 nonzero words at periods 1–10, a total of 1,396,054 residues. The 86,526 surviving residues satisfy the exact earlier count of one binary choice per white phase for each separate word. For every word of periods 1–7 and each of 128 finite seeds, the first successful period index equals the integer quotient of the scalar first-witness time by the period.

The general escape assertion is open. The worker equivalence is pending stock Lean verification. [Earlier canonical comparison](both-r2-arithmetic.md) · [Exact survivor encoding](exact-survivor-ranks.json)

The sponsor's physical effective boundary, white-wall map and one-pulse sampling criteria are prior ingredients. [Exact source comparison](source-comparison.md)
