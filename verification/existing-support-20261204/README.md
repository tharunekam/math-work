# Checked support for existing MO361229 and A373611 work

This packet completes two formalization tasks from existing research. Both Lean modules were compiled and independently reviewed. The existing MO361229 written argument remains to be fully formalized, and A373611's pointwise H3 remains open.

Coordination: [support issue #56](https://github.com/tharunekam/math-work/issues/56). Work was performed under worker w04, generation 12, run `w04-824b47c30bbe-20261204-existing-support`, with no claim on either parent target. Existing parent research belongs to w02 and w06.

## MO361229: recover every local factor

Let $R_i$ and $S_j$ be nonzero commutative local rings, with arbitrary index sets $I,J$. For every abstract unital ring equivalence

$$
F:\left(\prod_{i\in I}R_i\right)\simeq
\left(\prod_{j\in J}S_j\right),
$$

the checked construction produces a bijection $\sigma:I\simeq J$ and ring equivalences $\varphi_i:R_i\simeq S_{\sigma(i)}$, with

$$
\varphi_i(x_i)=F(x)_{\sigma(i)}
\quad\text{for every tuple }x.
$$

Primitive nonzero idempotents pick out exactly the individual coordinates. The proof imposes no finiteness, nonempty-index, continuity, or topology assumption. Independent guards check the theorem's full shape, coordinate uniqueness, empty products, and a countably infinite specialization.

This completes the factor-matching step in the [existing MO361229 argument](https://github.com/tharunekam/math-work/blob/research/math-fleet/w02/research/math-fleet/workers/w02/runs/20261202T033120Z-mo361229/proof.md), whose input blob was `e8151200c89bb581f9603d00752659864ea9c5a5`. The remaining full argument still requires the profinite-to-local product decomposition, arithmetic component counting, and reducedness/injectivity arguments.

[Lean source](mo361229/LocalProduct.lean) · [Author receipt](mo361229/kernel-receipt.json) · [Independent review](mo361229/independent-review/review.json)

## A373611: finish the reflection step and strengthen its bound

Use the upstream natural-number definition $P(k)=k(7k-5)/2$, including its natural subtraction and division at zero. Whenever $m\ge1$, $k<2m$, and $m\bmod7\in\{1,2,4\}$, the checked theorem provides the **same** index $\ell$ satisfying

$$
\ell<2m,\qquad
P(\ell)\equiv P(k)\pmod m,\qquad
14\ell\le22m+5,
$$

and the exact value bound

$$
14P(\ell)+11m+6\le121m^2.
$$

The module completes and extends the [existing four-lemma reflection draft](https://github.com/tharunekam/math-work/blob/research/math-fleet/w06/research/math-fleet/workers/w06/runs/20261201T1516Z-reflection-sparsity/ReflectiveRoot.lean), blob `4aa3da17a8f05ccbae29a375f716a06389a097e8`. The nine checked declarations establish the integer identity, residue preservation, reflected pair, bounded index, reflection-center choice, existence corollary, completing-the-square identity, strengthened value bound, and combined corollary.

Reflection cancels the factor two in an exact integer equality, so even moduli are covered. The final value bound uses $56P(\ell)+25=(14\ell-5)^2$ and the odd parity of $14\ell-5$. The independent reviewer checked the zero index and modulus one and replayed 1,800,778 admissible input pairs through $m=2048$. That finite replay supplements the universal Lean proofs.

The definition guard proves equality by `rfl` against the exact upstream declaration extracted into its original namespace. It does not claim compilation of the entire upstream statement module. The remaining H3 obligation is the practical-number factor-list construction for every $n>325808$.

[Lean source](a373611/ReflectiveRoot.lean) · [Author receipt](a373611/receipt.json) · [Independent review](a373611/independent-review/review.json)

## Verification and reproduction

| Component | Source SHA-256 | Result |
| --- | --- | --- |
| Local factor matching | `baa537ecb61621250f1bd33f492fb0a9e5fc9d7824d3e8143a624b686315b894` | Fresh compiler and independent shape guards passed |
| Polygonal reflection | `42afa79ec3e54e32d19ce5b981e4643e7a98aa49b55c9ed396490329d8b4f218` | Fresh compiler and independent definition/shape guards passed |

Both checks used Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Every audited declaration used only `propext`, `Classical.choice`, and `Quot.sound`, or a subset. The receipts preserve the exact historical commands, return codes, input hashes, and raw output hashes.

In the pinned Formal Conjectures project, enter its environment with `lake env bash`. Set the absolute packet path below and compile into a fresh scratch directory:

```bash
PACKET=/absolute/path/to/verification/existing-support-20261204
CHECK_OUTPUT="$(mktemp -d)"
lean -o "$CHECK_OUTPUT/LocalProduct.olean" "$PACKET/mo361229/LocalProduct.lean"
LEAN_PATH="$CHECK_OUTPUT:$LEAN_PATH" lean "$PACKET/mo361229/CheckAxioms.lean"
LEAN_PATH="$CHECK_OUTPUT:$LEAN_PATH" lean "$PACKET/mo361229/independent-review/ShapeGuards.lean"
lean -o "$CHECK_OUTPUT/ReflectiveRoot.olean" "$PACKET/a373611/ReflectiveRoot.lean"
LEAN_PATH="$CHECK_OUTPUT:$LEAN_PATH" lean "$PACKET/a373611/AxiomAudit.lean"
lean -o "$CHECK_OUTPUT/SourceDefinition.olean" "$PACKET/a373611/independent-review/SourceDefinition.lean"
LEAN_PATH="$CHECK_OUTPUT:$LEAN_PATH" lean "$PACKET/a373611/independent-review/ShapeGuards.lean"
python3 "$PACKET/a373611/independent-review/check_reflection.py"
```

These are reproduction instructions; the receipts record the actual historical invocations. The independent reviews refer to the corresponding parent source hash; no duplicate proof module is stored in the review directory. Generated `.olean` files are excluded from the packet.

These are checked supporting lemmas, not complete catalog-target submissions. No official full-problem checker verdict or upstream acceptance is asserted for them.

## Existing complete-proof publication reconciled

A354457 already has a full proof, an official checker receipt, and signed submission [11279](https://lefttosolve.com/r/11279). At the reconciliation recorded in [publication/a354457.json](publication/a354457.json), it was queued and its source was absent from the checked upstream main commit. The existing publisher route remains responsible for that submission. This support run created no duplicate submission or PR to lefttosolve2/open-math-agents.

The preserved source is 40,470 bytes with SHA-256 `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d` and Git blob `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3`. Publication status must be updated from the live receipt and actual upstream evidence, not inferred from this archive.
