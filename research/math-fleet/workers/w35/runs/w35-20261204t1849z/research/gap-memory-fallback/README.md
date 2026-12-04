# Lower-memory contingency for the squarefree gap certificate

The unchanged compact certificate and current official target should run first.
This directory does not alter either frozen candidate. The actual pinned Lean
4.33.1 kernel has already accepted the original 2,821-node compact certificate
in a core-only module with no axioms in 82.192 s (2,901,024 KiB peak RSS,
4,096-MB Lean ceiling). That is not a full Mathlib checker result. The original
alternative 503-piece split failed at a 2,048-MB ceiling after ~107 s, so a
larger source and more declarations were not a demonstrated improvement.

If the actual Lean/host report specifically points at `cert_ok`:

1. Preserve the authentic `Cert`, `check`, exact tree literal, the full existing
   mathematical soundness proof, and the exact output `check cert [] 1 1 3 = true`.
   Keep the first failed command and physical-memory measurements distinct from any
   later trial. A shutdown in setup is not evidence to change this certificate.
2. The smallest source experiment is to move the unchanged computational certificate
   declaration and `cert_ok` directly after `check`, before the general Mathlib
   soundness lemmas. This removes accumulated local declarations from the point at
   which the kernel normalizes the certificate without altering its proof. It does
   not reduce imported Mathlib memory, and its benefit is not established.
3. In a fresh small benchmark, compare the existing proof with the generic streaming
   evaluator in `EquivalentCheckerCore.lean` on the unchanged concrete tree. The
   original `candOk` materializes `subl rts` and then computes `lprod` of each
   intermediate list. The replacement carries the product while visiting the same
   ordered subsets, then calls precisely the same `candLoop`, integer tests, and
   witness checks. The kernel proved `checkStream c rts n d L = check c rts n d L`
   for **all** trees and all states, and the corresponding transport of a true result.
   Only propext and Quot.sound occur in the equivalence. The input certificate has
   1,518 advancing nodes, 53,273 subset products, maximum seven current roots, and
   maximum depth 119 (see geometry.json). Fewer intermediate objects may lower
   memory, but the full benchmark has not been run and no saving is asserted.
4. If peak remains in a single definitional equality, try a small **weighted**
   frontier rather than the failed uniform size-32 scheme. Put only 4–16 balanced
   subtrees in opaque proof declarations; keep their Cert inputs transparent or use
   explicit projections of the unchanged literal. Select by candidate-subset cost,
   not purely total node count. Use the previous kernel-checked subproofs when
   composing the parent; never silently replace an unchecked subproof with a
   premise, native evaluation, or an oracle. Validate structural reconstruction
   and profile peak private memory before adopting any change.

The lightweight profiling script independently traverses the real advance and
branch states and counts candidate operations. It is diagnostic only; terminal
T arithmetic is not an acceptance claim. No fresh whole-certificate evaluation
was launched for this contingency. Every published `cert_ok` must still be
verified on its exact final source by the official checker.
