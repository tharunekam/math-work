# A finite maximum-clique trace certificate for consecutive diagonal Ramsey numbers

Write $R_k=R(k,k)$. The kernel-verified inequalities are $R_{k+1}\le68R_k$ and $R_{k+d}\le68^dR_k$ for every natural $k\ge256$ and $d\ge0$.

The qualitative bounded-ratio result for cliques follows from the dense-graph vertex-deletion theorem of David Conlon, Jacob Fox and Benny Sudakov. Wigderson discusses their theorem and proves a bound of $4/\varepsilon$ for a balanced critical graph in Proposition 1.4. Here we specialize the maximum-clique proof of the Erdős–Szemerédi sparse Ramsey theorem, combine it with the opposite-color neighborhoods in Wigderson’s argument, and use the classical Erdős first-moment lower bound. [Wigderson, *Ramsey numbers upon vertex deletion*, Journal of Graph Theory (2024)](https://doi.org/10.1002/jgt.23093). [Wigderson, *Ramsey numbers upon vertex deletion*, author’s paper](https://n.ethz.ch/~ywigderson/math/publications/VertexDeleted.pdf). [Wigderson, *Ramsey Theory*, §8.1](https://n.ethz.ch/~ywigderson/math/static/RamseyTheory2024LectureNotes.pdf).

Fix a graph with neither a red nor a blue clique of order $k+1$. Pick a vertex $v$, its red neighborhood $S$, and a largest red clique $I\subseteq S$, of size $m<k$. For each $x\in S\setminus I$, its trace consists of the vertices of $I$ joined to $x$ in blue. For a set $T\subseteq I$ of size $t$, the vertices with trace contained in $T$ have no red clique of size $t+1$. Such a clique would grow $I$ by replacing $T$. This family also has no blue clique of order $k+1$. Its size is therefore less than $R(t+1,k+1)$.

When $t\le m$, the families indexed by $t$-subsets of $I$ cover all vertices with trace size at most $t$. For every $i\in I$, the vertices counted by its blue incidences are red neighbors of $v$ and blue neighbors of $i$, so there are at most $R_k-1$. Counting the traces of size greater than $t$ gives

$$|S|\le m+\binom mt [R(t+1,k+1)-1]+\left\lfloor\frac{m(R_k-1)}{t+1}\right\rfloor.$$

When $m<t$, $S$ itself has size less than $R(t+1,k+1)$.

Set $t=\lfloor k/32\rfloor$. Erdős–Szekeres bounds the small-trace contribution by $\binom kt\binom{k+t}t$. We estimate the two factors with individual terms of $(31+1)^n$. With $u=t+1$, the kernel checks $32^{32}\le128\cdot31^{31}$ and $32^{33}\le128\cdot31^{32}$. The product is at most $2^{14u}\le 2^{\lfloor(k-2)/2\rfloor}<R_k$ for all $k\ge256$. Since $m\le k-1\le R_k-1$ and $k\le32(t+1)$, this yields $|S|\le34(R_k-1)$. The same estimate applies to blue degree. Both degrees sum to the order minus one, giving the factor 68.

The estimate gives $0\le\log R_{k+d}-\log R_k\le d\log68$ for sufficiently large $k$. Different subsequential exponential rates at separated scales remain compatible with a bounded consecutive ratio.

## Reproduction

The accompanying workflow compiles all seven files from source with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It builds the published random-coloring proof at `yidiq7/ProbMethodCombinatorics@12a1781f83ae71745f9bf2ca67afb717125508e5` using the frozen compatibility edits from `554b1b04ba640ce80a68233abc9b0784d1269fa3`. The checker requires 23 named axiom audits, treats warnings as errors, and saves the Lean command, object and source digests, compiler output and compiled modules with the workflow run.

The checked final source has SHA-256 `24289ce13e2b7f8d564aaa2fb69e29ecde6670f39fb109339c358310e3c1918b`. The final compiler exited zero in 306.726 seconds and printed the five requested declarations with `propext`, `Classical.choice`, and `Quot.sound`. The native archive contains all seven source files, compiler outputs, executable commands and kernel objects. It includes the exact Windows object for the binomial Ramsey prerequisite and six Linux objects. The published and staged Lean source bytes are identical across those runs. Archive SHA-256 is `c190b0e91d83c9505e2a1f326ce57802a6281c6f0a0817571649a14f00744c2f`.
