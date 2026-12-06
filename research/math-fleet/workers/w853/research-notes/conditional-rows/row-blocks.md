# Comparing path permanents by conditioning on blocks of rows

Let D_ij=|i−j|, P=per D, and draw a permutation σ with probability ∏_i D_{iσ(i)}/P. All distance relabelings A considered below have precisely the same positive entries as D. Partition the rows into disjoint blocks B. The unordered image of each block is J_B=σ(B); these column sets partition all the columns. Their joint probability is ∏_B per D[B,J_B]/P. The one-block marginal is μ_B(J)=per D[B,J] per D[Bᶜ,Jᶜ]/P. Conditional on the column partition, the permutations inside the blocks are independent with their natural restricted weights.

Jensen for the positive random variable ∏_B per A[B,J_B]/per D[B,J_B] proves
```
log(per A / P) ≥ Σ_{B,J:μ_B(J)>0} μ_B(J) log(per A[B,J]/per D[B,J]).
```
Indeed its expectation is per A/P by expansion over the column partitions. The marginal sum uses linearity of expectation. In particular the column sets need not be independent under μ. Singleton blocks recover the usual band-count Jensen comparison. The amount recovered by merging two blocks is a conditional log-sum inequality.

## Integer computations

With two omitted rows fixed, the script computes all possible pairs of omitted columns using the forward and transposed open-slot states of ../../arithmetic/natural-adjoint.md. Before the first omitted column the balance equals the count of retained rows already processed minus the count of available columns processed. Between omissions the balance is one larger. After the two omissions it is two larger. Precompute the backwards completion covectors for that last sector. For each first omission, move the defect vector forward until each possible second omission and contract with its suffix covector. This costs O(n⁵) integer operations per fixed row pair. Every two-column table is tested against both exact single-minor Laplace contractions, and every block's total alternating-free expansion is checked against P. For a block of three, first fix one omitted column and run the same rectangular transfer for the other two. Restrict successive column indices to increasing order so every corner is counted once.

The log bounds use 30 terms of 2 atanh((y−x)/(y+x)), with directed rounding at precision 10⁻¹². For negative terms the implementation also subtracts an upper geometric bound on the entire remaining tail. All block and minor weights are integers. A strictly positive printed lower bound for a swap therefore certifies its actual endpoint inequality. A nonpositive bound leaves that comparison open by this particular estimate.

Run `node block-conditional-jensen.js 3 32` and `node triple-conditional-jensen.js 3 26` with `natural-adjoint.js` available alongside (the copy is identical to ../../arithmetic/natural-adjoint.js). The two-row run covers 465 order/swap cases: 283 strictly positive singleton lower bounds, 377 strictly positive two-row lower bounds. Three-row partitions certify 22 further cases in their tested range that the consecutive pairs missed. These counts refer to methods for these cases; smaller dimensions already have independent proofs by other means. No full-root Lean verdict follows from a row-block bound alone.
