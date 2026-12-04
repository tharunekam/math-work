# Finiteness for bounded rational products

## Result

BoundedFactors.lean proves the following complete generic theorem:

> For every fixed natural k, positive natural A, and arbitrary natural B, the finite sets s of positive naturals satisfying s.card ≤ k and A · ∏(q+1) = B · ∏q form a finite set.

The theorem is `MathFleet.W36.finite_product_solutions`. Its set predicate is `ProductSolutions A B k`. The corollary `finite_solution_products` proves that the corresponding products ∏q also form a finite set.

This is stronger than requiring 0 < A < B: when B ≤ A, the only possible solution is the empty set. When B < A even the empty set is not a solution, but finiteness needs only the subset-of-singleton statement.

## Proof

1. For rational f(q) in [0,1], induction over a finite set gives 1 − ∑(1 − f(q)) ≤ ∏f(q).
2. Suppose A < B and s.card ≤ k. The integer product equation gives ∏ q/(q+1) = A/B. If every q in s were at least Bk, then ∑ 1/(q+1) ≤ k/(Bk+1) < 1/B ≤ 1−A/B, contradicting the first inequality. Therefore some q in s satisfies **q < Bk**. This is `exists_small_factor`; it needs no separate positivity assumption on s.
3. If B ≤ A and s is nonempty with positive elements, then ∏q < ∏(q+1). Multiplying by A > 0 contradicts A · ∏(q+1) = B · ∏q. Thus s is empty.
4. Induct on k. In the A < B case, choose q < B(k+1). The erased set t=s.erase q has at most k elements and satisfies A(q+1) · ∏(r+1) = Bq · ∏r. The induction hypothesis applies because A(q+1)>0. There are only finitely many q below B(k+1), and each collection of erased sets is finite. Taking their finite union after inserting q proves the result.

All six theorem declarations have no sorry, admit or custom axioms. Each transitive axiom report contains only propext, Classical.choice and Quot.sound.

## Verification

The exact command, compiler identity, dependency commits, source SHA-256, complete stdout/stderr, exit status and elapsed time are recorded in `BoundedFactors.receipt.json`.

The final source was compiled using the pinned Lean 4.33.1 compiler with `-DwarningAsError=true`, after sourcing `lean-env/environment.sh`. The environment contains explicit LEAN_PATH entries for the pinned Formal Conjectures and its installed package builds. Direct Lean invocation avoids the package-manager lock held by unrelated initial module builds.

The worker commit in the receipt is the pre-checkpoint parent revision; the source hash binds the checked file bytes to the subsequent checkpoint commit.

## Scope for Erdős 1052

Taking A=1 and B=2 gives finiteness of positive factor sets of bounded cardinality whose product of successors is twice their product. Their products also form a finite set.

This **does not prove** an unconditional bound on the number of prime factors of unitary perfect numbers. A separate bridge from maximal prime-power factors to this product equation is needed, as is a uniform cardinality bound to settle the complete Erdős 1052 finiteness conjecture. The current result is a fully proved helper, not completion of the root problem.

