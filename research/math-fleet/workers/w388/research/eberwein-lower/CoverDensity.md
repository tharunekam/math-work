# Cover lengths and remaining uncovered positions

Let the old cutoff be (u), let (z\ge u), and reserve a set (P) of (r) primes in ((u,z]). For any assignment of the old residue classes, let (S) contain its uncovered positions in ([1,H]). Then

$$
 |S|\ge (r+1)\left\lfloor\frac{H}{Y(z)+1}\right\rfloor.
$$

Every block of length (Y(z)+1) contains at least (r+1) old survivors. Otherwise assign one unused prime to each survivor, translate that block to start at one, and obtain a cover longer than (Y(z)). The estimate holds for every translate and imposes no random-phase hypothesis.

For (Q=\prod_{p\le u}p), assign each old class zero. On long intervals the proportion of old survivors is exactly (\varphi(Q)/Q) in the limit by periodicity. Clearing the resulting inequality gives

$$
 (r+1)Q\le (Y(z)+1)\varphi(Q).
$$

The Lean candidate proves this finite inequality from Mathlib's bound for coprime counts in a translated interval. It applies that bound to lengths (kQ(Y(z)+1)) and takes the explicit integer (k=\varphi(Q)+1) in a contradiction. `BlockRepair.lean` contains the earlier combinatorial argument used for the independent Rankin-scale route. Verification for the new source remains pending.

An external stronger covering result was formalized by Boris Alexeev at `plby/lean-proofs@8822f7d` from the tilted construction posted by DottedCalculator and credited to GPT 5.6 Sol. Its original compiler is Lean 4.33.0. The W388 donor replay checks its transitive axioms and the equality of its maximum with the two literal registered catalogue declarations. [Original Lean theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos4Tilted.lean) · [Canonical residue equivalence](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos4/TiltedMaxima.lean) · [Manuscript](https://github.com/DottedCalculator/ai-math/blob/0d80ce3de4bac2987e827bc88222aad48bf67386/Erdos_4_GPT_5.6_Sol.pdf)
