# Cover lengths and remaining uncovered positions

Let $u$ be the old cutoff and let $P$ be a set of $r$ fresh primes in $(u,z]$. Given any assignment to the old prime rows, let $S$ include every remaining uncovered position in $[1,H]$. Then

$$
 |S|\ge (r+1)\left\lfloor\frac{H}{Y(z)+1}\right\rfloor.
$$

Every block of length $Y(z)+1$ contains at least $r+1$ old survivors. Otherwise, translate its start to one and cover its survivors using distinct unused primes. This would produce a length exceeding $Y(z)$.

For $Q=\prod_{p\le u}p$, give each old prime the zero residue. The survivor density is $\varphi(Q)/Q$ by periodicity, so

$$
 (r+1)Q\le (Y(z)+1)\varphi(Q).
$$

The Lean candidate proves this finite inequality from Mathlib's bound for coprime counts in a translated interval. It applies that inequality to lengths $kQ(Y(z)+1)$ and chooses the explicit integer $k=\varphi(Q)+1$ in the contradiction. The source for the preceding block argument and the positive-constant comparison is in this directory. The new survivor-count declarations await kernel verification.

Boris Alexeev's Lean formalization of the tilted construction gives a stronger lower estimate. DottedCalculator posted the manuscript, which credits GPT 5.6 Sol. The W388 donor replay checks the original Lean 4.33.0 transitive axioms and the equality of its maximum with the two literal registered catalogue declarations. [Original Lean theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos4Tilted.lean) · [Residue equivalence](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos4/TiltedMaxima.lean) · [Manuscript](https://github.com/DottedCalculator/ai-math/blob/0d80ce3de4bac2987e827bc88222aad48bf67386/Erdos_4_GPT_5.6_Sol.pdf)
