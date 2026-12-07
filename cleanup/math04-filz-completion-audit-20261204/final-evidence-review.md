# Final review of statement fidelity and official acceptance

**The pinned statement expresses the full prime-circle conjecture for every even order at least four. The official job explicitly accepted the root proof in PR 140472.** This update resolves the statement-file and job-log questions left open in earlier reviews. The exact axiom subset used by the submitted theorem and the proof's blob ID at the tested temporary merge remain unobserved.

## What the statement proves

The archived `statements/arxiv-1804.07104.lean` imports only `Mathlib`. In namespace `OMA.S_arxiv_1804_07104`, lines 17–18 declare the following type. I compared these binders and the body with the file after normalizing whitespace.

```lean
∀ n : ℕ, 2 ≤ n → ∃ a : Fin (2 * n) ≃ Fin (2 * n),
  ∀ k : Fin (2 * n), ((a k).val + 1 + ((a (finRotate (2 * n) k)).val + 1)).Prime
```

There are no additional parameters, section hypotheses, class assumptions, parity conditions on the half-order, or upper cutoffs. An equivalence uses every label exactly once. Adding one to each natural-valued coordinate labels the vertices from 1 to `2*n`. The proof's `rotationIndex` (1982–1988) identifies the successor with addition of one modulo the order for all required orders. Quantifying over every position includes the edge from the last vertex to the first. Conversely, following a Hamilton cycle in the prime-sum graph gives precisely such an equivalence after subtracting one from the labels. This is Conjecture 1 as stated on printed page 3 of Chen, Fu and Guo. The statement file credits the formalization to `pyaf`. [Canonical statement](statement.lean) · [Original statement and historical context](source-fidelity-and-provenance.md)

The statement's body is a deliberate `sorry` placeholder at line 19. The merged proof imports its module and references `OMA.S_arxiv_1804_07104.main` exactly twice, on lines 22 and 10694, each time to obtain its type via `type_of%`. The outermost `OMA.solution` supplies the local reduction applied to `Child1.child1_solution` and `Child2.child2_solution`. The latter invokes an unconditional all-even-order circle theorem, ignoring its auxiliary negative-stride premise. The submitted source has no explicit use of the placeholder's proof value. An elaborated dependency on `sorryAx` would fall outside the policy that the official job says the proof passed. I did not independently inspect an elaborated proof object or execute Lean.

## Which inputs are identified

| Input | Result |
|---|---|
| Canonical statement | Independently recomputed 713 bytes, SHA-256 `c7f356fa36a6e6cc8b4a763c0c00736917c05dd5990f3c4a8ac0797eb1213f31`, Git blob `ec1c06ce3f56984dbe8399cf1cdf4a58f8af0cb3`. The two-revision retrieval receipt records identical statement bytes at tested merge `b81b605eaea4cb120f454e3af2a89470b1bc5c15` and final merge `3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc`. |
| Tested proof | The official checkout log names the temporary PR merge, head `21f4ba98cf6a9723e803a89cd7e85dee58693c23`, base `e496adbd5ed3c0d14c19592db930fe73b7ff31dc`, and changed path `proofs/arxiv-1804.07104.lean`. The official checker was invoked on that path. |
| Final merged proof | Independently recomputed 420,808 bytes, SHA-256 `563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d`, Git blob `6a24fe84c34a1e433256e6156f8ed5db9e25ab0b`. The separate merge receipt identifies the same PR head and its December 3 merge. The November 30 job printed no proof digest, and this audit has no direct retrieval of the proof blob at the tested temporary merge. |

The two-revision byte comparison applies to the **statement**. For the **proof**, the link between the checked submission and the canonical result rests on the PR, head, submission path and merge records. The final proof's measured digest identifies the bytes available for independent examination. [Statement comparison](statement-comparison-receipt.json) · [Merge information](canonical-input-receipt.json) · [Merged proof digest](proof-digest.json)

## What the official job says

The full archived log is for run `46364101529`, job `141665661726`, in `lefttosolve2/open-math-agents`. Lines here count the decoded log string from one. Lines 101, 111 and 233–236 give the checkout and the two parents. Line 259 records the added proof path. Lines 361–367 identify the invocation of `tools/check.sh` on that path. Line 378 gives its explicit recorded verdict:

```text
2026-11-30T06:18:12.2821405Z accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

The invocation allowed the shell to continue after the checker. The later step independently inspected the saved verdict and required the literal value `accepted` for success (409–410). Job metadata records success for both “Compile and audit axioms” and “Fail unless accepted.” This establishes an official accepted result for this submission. “Within” identifies the allowed set; the log has no explicit array of axioms used. An exact set in the PR author's description remains an author report.

The local `verdict.json` is an annotated extract. I checked its accepted line against the log and independently matched its recorded digests for the UTF-8 log, wrapper, metadata, extractor, statement and merged proof. The decoded 431-line log has SHA-256 `cb8a457430c39a71526ed31269720bbe1e05f77b7cd853ec9781e3c151c3301b`. The log separately identifies uploaded verdict artifact `15352851061` and its ZIP digest `df9c0c4f1ed57ff150e5d04036ff52cde04234c1fcaa82bae8f823c417bcbed8`. The original ZIP was not obtained. The checker implementation itself was not inspected in this review. [Official verdict extract](verdict.json) · [Archived job log](official-job-log.json) · [Job metadata](official-job-metadata.json)

The site certificate supplies an additional signed attestation for the same PR. Its `firstSolution` field is false. The author's formalization audit and the official checker outcome leave the site's separate community statement-fidelity and novelty reviews pending as of the recorded observation. No new proof was submitted and no local Lean rebuild was performed. [Signed certificate review](signed-evidence-review.md)

## Public arithmetic receipt

The raw local arithmetic receipt recorded the session-specific workspace prefix in exactly three original values, `cwd`, `worker_argv[2]`, and `worker_argv[5]`. A public derivative substitutes `<workspace>` for that prefix in those three values and adds a `public_derivation` object listing the transformation and original digest. The ordinary runtime executable path is preserved. I reversed those three substitutions in memory, removed the annotation, and compared the complete resulting JSON object with the original. They matched. The raw receipt remained untouched.

| Receipt or output | SHA-256 |
|---|---|
| Raw arithmetic receipt retained locally | `069f25a1bce33c9c3fff76eaf1ebc61700b9e0d909fa377fe03028d55c0cbac4` |
| Public arithmetic receipt | `47a856a5032f1767c59e13c7ef8a9355d3d8eb6dd9f9a1fe16ac7a6139291309` |
| Worker stdout, preserved in both | `149aff0602e76ade4c5e068164daf78cfb32ae6fa5b5493056e4aec73bef93f6` |

Every arithmetic result, source/script hash, exit status, stderr value, and worker stdout value is preserved. The public derivative's own file digest differs as a consequence of its annotation and three prefix replacements. [Public arithmetic receipt](arithmetic-replay-public-receipt.json)
