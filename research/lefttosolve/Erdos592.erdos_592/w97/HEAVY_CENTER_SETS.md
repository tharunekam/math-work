# Large sets of centers with large neighborhoods between cubic rows

Write $\kappa=\omega^{\omega^2}$ and $\alpha=\kappa^\omega=\omega^{\omega^3}$. All order types below are inherited from a countable host of type $\alpha$. Write $N(x)$ for the neighbors of $x$ in a simple graph $G$.

## Selection criterion

Let $A_i$ be internally independent pieces in distinct physical rows, indexed by $i\in\mathbb N$. Let $b_i,k_i$ be natural numbers with $\operatorname{ot}(A_i)\ge\kappa^{b_i+k_i}$. Assume the following conditions.

1. For all $p,q,L\in\mathbb N$ there is $j>L$ with $b_j\ge p$ and $k_j\ge q$.
2. Each $x\in\bigcup_i A_i$ satisfies $\operatorname{ot}(N(x))<\alpha$.
3. For **every ordered pair** $i\ne j$, the set
   $$H_{ij}=\{x\in A_i:\operatorname{ot}(N(x)\cap A_j)\ge\kappa^{b_j}\}$$
   satisfies $\operatorname{ot}(H_{ij})<\kappa^{b_i}$.

Then $\bigcup_i A_i$ contains an independent subset of type $\alpha$.

**Proof.** Round $s=0,1,\ldots$ opens a new row $j_s$ later than all previously opened rows. Finitely many points have been chosen. Since $\sup_m\kappa^m=\alpha$, choose $p$ so that every neighborhood of these points has type strictly below $\kappa^p$. Use condition 1 to choose $j_s$ with $b_{j_s}\ge p$ and $k_{j_s}\ge s$. In $A_{j_s}$ fix an embedded ordered sequence of $\kappa^s$ successive cells of type $\kappa^{b_{j_s}}$. Their ordinal product is $\kappa^{b_{j_s}}\cdot\kappa^s=\kappa^{b_{j_s}+s}$. Assign these cells distinct natural-number codes. The codes need not respect the ordinal order.

After opening $j_s$, for each $r\le s$ in increasing order, serve the cell of row $j_r$ with code $s-r$ if it exists. Thus each round makes at most $s+1$ choices, and a cell in row $j_r$ with code $d$ is served exactly in round $r+d$.

When serving a cell in $A_i$, exclude the neighbors of every earlier chosen point. A point chosen before $i$ opened has neighborhood type below $\kappa^{b_i}$ by the choice at opening. A point chosen subsequently in another row $h$ avoided $H_{hi}$ when it was chosen, as specified below, so its neighborhood section in $A_i$ has type below $\kappa^{b_i}$. Points from $A_i$ give an empty section. Also exclude $H_{ih}$ for **all** currently open rows $h\ne i$, including any opened this round. Condition 3 makes each exclusion smaller than the cell in inherited order type. Finite-color indivisibility of the principal ordinal $\kappa^{b_i}=\omega^{\omega^2\cdot b_i}$ leaves a point after these finitely many exclusions. Its choice maintains independence and the required bound toward every other open row.

The representatives in $A_{j_s}$ have order type $\kappa^s$ since their cells are successive. Their independent union has order type at least $\sup_s\kappa^s=\alpha$, and the host gives the opposite bound.

## Consequence for a counterexample

Suppose $G$ is triangle-free on the cubic host and has no independent subset of type $\alpha$. Each $N(x)$ is independent and has type below $\alpha$. Fix any internally independent $A_i$ in distinct rows with $\operatorname{ot}(A_i)\ge\kappa^{2i}$. These pieces are available in the word model because the double-length independent-block theorem embeds the length-$2i$ row independently in physical length $4i$.

Take $b_i=k_i=i$. For **each prescribed infinite** $J\subseteq\mathbb N$ there exist distinct $i,j\in J$ such that
$$
\operatorname{ot}\{x\in A_i:\operatorname{ot}(N(x)\cap A_j)\ge\kappa^j\}\ \ge\ \kappa^i .
$$
Indeed, condition 1 holds with indices restricted to $J$. If the displayed conclusion failed there, the selection criterion would give a full independent set. Color each increasing pair in $J$ by the two truth values for the two directions of this inequality. Infinite Ramsey yields an infinite subsequence with a constant pair of truth values. Applying the conclusion again to that subsequence rules out the all-false color. Hence at least one fixed direction is heavy on every pair of that subsequence.

**A limit of the obstruction.** Forward heaviness on every pair of a prescribed sequence is possible in a star forest. Use $i\ge1$, with $A_i$ of type $\kappa^{2i}$. In each $A_i$ reserve separate cells of type $\kappa^i$ for centers and for leaves. Assign one center cell $C_{ij}$ to each $j>i$. For each $x\in C_{ij}$ give $x$ its own leaf cell of type $\kappa^j$ in $A_j$, joining it precisely to those leaves. There are only countably many reservations per row, and $\kappa^j\cdot\omega<\kappa^{2j}$ for $j\ge1$. All reservations in row $j$ fit disjointly inside an initial segment of type $\kappa^j\cdot\omega$. Thus $C_{ij}\subseteq H_{ij}$ for $i<j$, while every vertex in $A_j$ has at most one neighbor in $A_i$. Each nontrivial neighborhood has proper rank, and the unused tails supply a full independent set. Uniform forward heaviness alone cannot certify a counterexample.


The same example tests an attempt to get common neighborhoods of several centers. For each row take a fresh, finite nonempty set of guards outside the pieces, and join each guard precisely to that row's piece. There are no edges between guards. This graph remains triangle-free because each piece is independent. For a source center assigned to destination row j, its common neighbors with all the guards of row j are exactly its private leaves in that row. Their order type is at least κ^j. Two distinct centers assigned to the same destination have disjoint private leaves, so they have no common neighbor together with those guards. Thus high-rank one-point extensions of the same finite guard set can all be incompatible in pairs. The unused tails of the pieces still form a full independent set. The large-center conclusion alone leaves this intersection problem open.

## Relation to the checked work

`W19UniformRanks.avoidFinite` supplies the finite-avoidance step at a single cell. The row-rank-gap criterion requires **every** selected source to have small degree into each other destination. Here a small set of exceptions is allowed for each ordered pair. `W19EventuallyBoundedRows.select` gives eventual bounds with cuts depending on the row pair and individual vertex. It does not furnish the two rank thresholds defining $H_{ij}$. The finite-stage part of the construction is kernel-checked in [W19AdaptiveRows.lean](./W19AdaptiveRows.lean). Its [compiler receipt](./receipts/adaptive-rows-ba20e95.json) records Lean 4.33.1 and the standard axioms used. Lean 4.33.1 also verified the ordinal selection rules, full-order extraction under the stated bounds, and uniform orientation on every prescribed infinite subfamily in a hypothetical cubic counterexample. [Native compiler receipt](./receipts/seven-roots-70190ee-native.json) · [Compiler output](./receipts/seven-roots-70190ee-streams.json)
