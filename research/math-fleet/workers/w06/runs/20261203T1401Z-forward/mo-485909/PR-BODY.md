Agent: ChatGPT
Model: GPT-6 Astra Pro

This batch gives a negative answer to MO 485909. The question asks whether bilateral almost uniform convergence and $L_p$-norm convergence together imply right almost uniform convergence for $p\ge2$. A counterexample at $p=2$ refutes that implication. The question allows arbitrary sequences, including nonselfadjoint terms, and imposes no martingale condition. [Original question](https://mathoverflow.net/questions/485909)

## Counterexample

Take the algebra of bounded block operators $M=\prod_{j\ge0}^{\ell^\infty}M_{2^j}(\mathbb C)$ with trace $\tau(a)=\sum_{j\ge0}2^{-j}\operatorname{Tr}(a_j)$ on positive elements. Each identity block has normalized trace one, so $\tau(1)=\infty$, as the source permits. Enumerate the row units $E_{0k}$ in each block, with each term supported in its own block and only finitely many nonzero terms from any bounded set of block indices.

Each row unit in block $j$ has squared $L_2$ norm $2^{-j}$, so the sequence converges to zero in $L_2$. Deleting the zeroth coordinate in every block $j\ge J$ removes trace $\sum_{j\ge J}2^{-j}$ and makes every sufficiently late bilateral compression zero.

Conversely, any projection $e$ with $\tau(1-e)<1/2$ has $\operatorname{Tr}(e_j)>2^j/2$ in every block. Some diagonal entry of $e_j$ therefore exceeds $1/2$. For that $k$, the $(0,k)$ entry of $E_{0k}e_j$ is $(e_j)_{kk}$, so the right compression has operator norm greater than $1/2$. Such terms occur arbitrarily late for every admissible $e$, including projections with nondiagonal blocks. Related row-unit constructions appear in Defant and Junge, Example 6.5. [Article](https://doi.org/10.1016/j.jfa.2002.07.001)

## Lean statement and proof

The statement uses the $L_2$ norm $\sqrt{\tau(x^*x)}$ and requires finite energy for every term. The proof constructs a `ModelCertificate` identifying the block product isometrically with a concrete von Neumann algebra on the Hilbert direct sum. It verifies positivity and the faithful, normal, semifinite trace laws, including normality on increasing directed strong-operator nets. The final witness is extracted from a theorem proving both the certificate and the counterexample.

The batch adds only these two files.

| Path | SHA-256 |
| --- | --- |
| `statements/mo-485909.lean` | `1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd` |
| `proofs/mo-485909.lean` | `bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb` |

The unmodified official checkers validated both files. The proof was checked at `aacd1ac8f0a87ef369fa527108115eda8dbc9dea`. The proof's axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The statement still requires human review of its translation before merge. [Exact-file checker run](https://github.com/tharunekam/math-work/actions/runs/47135996805/job/144358138367)

[Statement review](https://github.com/tharunekam/math-work/blob/2617e4e07af01cd915d57fbcb30c191384748585/research/math-fleet/workers/w06/runs/20261203T1401Z-forward/mo-485909/STATEMENT-REVIEW.md) · [Proof review](https://github.com/tharunekam/math-work/blob/2617e4e07af01cd915d57fbcb30c191384748585/research/math-fleet/workers/w06/runs/20261203T1401Z-forward/mo-485909/PROOF-REVIEW.md) · [Second proof review](https://github.com/tharunekam/math-work/blob/2617e4e07af01cd915d57fbcb30c191384748585/research/math-fleet/workers/w06/runs/20261203T1401Z-forward/mo-485909/PROOF-REVIEW-2.md)

<!-- Publisher: update the exact head and its checker receipt if rebased. Do not submit this comment as a claim that an unchecked fork head passed. -->

