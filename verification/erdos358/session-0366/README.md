# Existing Erdős 358 surrogate chain: session 0366

Session: `sess-20261211-2239-0366`.

Scope: verify the four existing first-moment research modules from immutable swarm commit `effe35af06ac2e01ac83f4a57ce2153e4d4f18fa`. Original mathematics belongs to w9061630; retain the existing injector repair and all prior H1 attribution. The three newly claimed modules are PrimeBlockUpper, MoserLengthSandwich, and MoserSublinearError. This is not a proof of the registered collision H2 or the full Erdős problem, and no upstream submission is authorized by this research receipt.

Owned source copies are under `lemmas/E358Surrogate0366/`; the original worker files remain unchanged. `source-bindings.json` records exact baseline and candidate bytes. The driver compares every original theorem/definition header, permits no changed imports, and saves a unified source diff for every module. Initially all four copies are byte-identical to the baseline. Local source authentication passed for all four source bindings, 27 declaration headers, and 24 named public axiom audits; no local Lean pass is claimed.

The scoped workflow `.github/workflows/e358-surrogate-0366.yml` checks the source and strict elaboration in Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each module must compile with synchronous elaboration and warnings as errors, pass exact named axiom audits allowing only propext, Classical.choice, and Quot.sound, then pass independent `leanchecker` replay. All commands, stdout, stderr, resource usage, source/object hashes, and failures are preserved as an artifact even on failure.

No module is considered verified until the actual hosted artifact is retrieved and authenticated. Future observed repairs belong only in the owned copies, with their original declaration signatures and source lineage preserved.

## Explicit lexical repair

Run 48895808787 reached the final module and showed that the original `maxLength_prefix` header `0<maxLength x` is tokenized using the imported Matroid `<m` notation, producing an invalid declaration. The owned copy writes `0 < maxLength x`. The source checker permits only this exact documented header-layout repair; it still rejects all other header changes. Its intended type is `∀ {x : ℕ}, 0 < maxLength x → total (maxLength x) < x`. The remaining fixes only annotate an intended real cast or normalize proof expressions, with original mathematical hypotheses and conclusions retained.
