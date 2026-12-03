# Exact replay of a balanced prime support

## Scope and current validation

The candidate proves exactly `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`. It is an unbounded conditional theorem about every natural input, every finite support satisfying the registered conditions, and every iteration count. It does not establish the remaining H3 or the original Erdős problem.

The exact [registered reduction](https://github.com/tharunekam/open-math-agents/blob/9bd5362d2209b85a33059824a7fcdfd1e1b5a178/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean) has Git blob `39c3b79102e2499a996e5e54c6b69e6782e95088` and SHA256 `33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb`. The frozen candidate is 8,128 bytes, SHA256 `c9ce81b881fcdf93bc31b14c0e5eb9eef86ae6d61d00e907ac3f9e34c061718d`, Git blob `c167ebeab306d12d3fe88a58c8671a7fe8a79e9a`.

The unchanged repository linter passes; `LINT.json` binds that result to the actual source and linter bytes. Hosted Lean compilation, the exact statement guard, and the axiom audit are still pending. Static lint and this ordinary argument are not kernel acceptance.

## Registered assumptions and conclusion

Write `A(S) = ∏ p ∈ S, (p+1)` and `B(S) = ∏ p ∈ S, p`. The assumptions are `x > 0`, the balance `x A(S) = D B(S)`, and, for every `p ∈ S`, primality, `p > 2`, `p ∤ D`, and `p < L`.

The pivot is the supremum of the prime factors of `x` that do not divide `D`, with empty supremum zero. If the pivot lies strictly between 2 and the current threshold, one step replaces `(x,L)` by `(x+x/p,p)`; otherwise the state stays fixed. Division is natural division throughout.

The conclusion says that the first coordinate is `D` at every iteration `k ≥ S.card`, and is strictly smaller than `D` at every earlier iteration `j < S.card`.

## Largest-prime identification

Let nonempty `S` have largest element `q`. Any prime `r` dividing `x` but not `D` divides `B(S)`, by the balance and primality. If `r` were absent from `S`, it would be coprime to every prime in `S`, hence to their product, a contradiction. Thus the filtered prime factors of `x` form a subset of `S`.

The largest support prime `q` divides `B(S)` and hence `x A(S)`. It cannot divide any factor `p+1` of `A(S)`: the support prime `p` is odd, so `2 | p+1`; if also `q | p+1`, the distinct primes 2 and `q` give `2q | p+1`. Positivity implies `2q ≤ p+1`, whereas maximality gives `p+1 ≤ q+1`. This contradicts `q > 2`.

Consequently `q` is coprime to `A(S)` and must divide `x`. Since `x` is positive, `q` belongs to its prime-factor set; since `q ∤ D`, it belongs to the filtered set. Subset inclusion and this maximal element together identify its supremum as `q`.

This argument does not identify the entire filtered set with `S`. For example, `D=8`, `x=5`, `L=6`, and `S={3,5}` satisfy `5·4·6 = 8·3·5`, while only 5 initially divides `x`. The registered orbit is `(5,6) → (6,5) → (8,3)`, followed by a fixed state.

## Exact quotient and erased balance

Put `U=S.erase q` and `y=x+x/q`. The established divisibility gives the exact equality `q(x/q)=x`. Split both finite products at `q` to obtain

`q · y · A(U) = x · (q+1) · A(U) = x · A(S) = D · B(S) = q · D · B(U)`.

Cancel the nonzero natural factor `q` to obtain `y A(U)=D B(U)`. Every element of `U` still has the registered primality and nondivisibility properties, and is strictly smaller than `q`. The next threshold is therefore exactly the one needed by the erased-support induction hypothesis. The step's guard holds because `2<q<L`.

Moreover, `x/q > 0`: otherwise exact divisibility would force `x=0`. Hence `x<y` and `y>0`. No rational arithmetic or assumption that natural division is automatically exact is used.

## Simultaneous erase induction

The induction property universally quantifies over the current numerator and threshold. This is necessary because both change at a step while `D` remains fixed. `Finset.eraseInduction` supplies the property for `U`, and `U.card+1=S.card` aligns the iteration indices.

If `S` is empty, the balance gives `x=D`. Every prime factor of `D` divides `D`, so the filtered set is empty, the pivot is zero, and the state is fixed for every threshold. `Function.iterate_fixed` proves the terminal clause for all iteration counts; the strict-before clause has no possible index.

For nonempty `S`, apply the erased-support hypothesis at `(y,q)`. Its iteration-zero conclusion yields `y≤D`: if `U.card=0`, terminal equality gives `y=D`; otherwise strict-before gives `y<D`. Combining this with `x<y` proves `x<D`, which is the original strict-before conclusion at iteration zero.

For every positive iteration count, the unprimed `Function.iterate_succ_apply` rewrites an iteration at `(x,L)` as one fewer iteration at its actual first successor `(y,q)`. The terminal and strict-before clauses then follow directly from the corresponding erased-support clause and the cardinality identity.

This covers the empty support, singleton support, zero iteration, exact terminal iteration, all later iterations, and arbitrary thresholds. The target permits `D=0`; with positive `x` and positive successor factors its balance is impossible, so no extra hypothesis excluding zero is introduced. The target's exclusion of support prime 2 is preserved and is used in the largest-prime argument.

## Source credit and API provenance

The finite-product coprimality pattern follows the existing [R47.H2 proof by @quenzburn](https://github.com/tharunekam/open-math-agents/blob/56874291a02b0ae0984d9e390993087dd65f5ea4/proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H2.lean), blob `cd2a64bef0ab5b5e96c89b95a0ef4f3847aa2023`. The odd-prime successor argument follows the private valuation helper in the selected repository's [R5.H2.R2.H1.R1 reduction](https://github.com/tharunekam/open-math-agents/blob/56874291a02b0ae0984d9e390993087dd65f5ea4/reductions/Erdos1052.erdos_1052.R5.H2.R2.H1.R1.lean), blob `2ee35507a34033e6655db3d3290cac5e6b60120e`. Exact snapshots are preserved under `sources/`.

The candidate proves its own auxiliary lemmas. It neither imports nor applies a sibling solution, a conditional reduction's conclusion, or the original conjecture. Its sole import is the exact registered parent reduction.

The API signatures were inspected at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; `sources/API_MANIFEST.json` records immutable paths, URLs, Git blobs and SHA256 digests. The proof uses prime-factor membership, prime divisibility and coprime-product equivalences; `Finset.max'`, supremum bounds and erase identities; exact natural quotient cancellation; `Finset.eraseInduction`; and the unprimed successor-iteration and fixed-point lemmas. The last theorem states the registered H1 directly, with a definitionally identical explicit quantified goal used only to unfold its leading local definitions.

## Remaining mathematical work

This reduction has three actual hypotheses. H2 already has its own exact proof. H3 remains a uniform bound on large prime factors of the binary seed under the registered stopping-orbit conditions. Completing this H1 establishes the replay theorem; it does not complete that bound, the immediate parent, or the original problem.
