# Independent review of the pending-proof verifier

**Result: pass for the bounded independent check.** The final driver, request, workflow and input packet can proceed to the hosted verification run. No fresh kernel verdict, submission eligibility, canonical registration, or upstream merge is established by this review.

## Reviewed identity

| Artifact | SHA-256 |
| --- | --- |
| `request.json` | `0e07c2ae44e109cf3076dfc71ba915c6a95aea79067696a5563db4f1f60606a7` |
| `verify.py` | `94591ce6999db7cf7f6a67bece653ef7a24b9d40950174b7ddc65432c49fe7b9` |
| `.github/workflows/w10-recovery-check.yml` | `acc62736abd303d7ebe74e7a5a20fcaa6cfa88585dc40054191f27495d23cb66` |
| Exact pending proof | `937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551` |

The reviewed packet contains 26 files and 245,813 bytes, plus the workflow. The JSON review records its complete final inventory. The selected proof is 69,285 bytes and retains its original archive status of pending kernel verification.

## Source and target review

The exact filename is `proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H4.R1.H4.R1.H4.R1.H2.lean`. Its final `OMA.solution` type agrees with the filename-derived target, the source manifest, and the actual static linter output. The target is a registered-style substep, not a claim to have solved the entire Green14 problem.

The independent reviewer compared the five selected archive Lean sources and four original ancestor receipts directly against `tharunekam/math-work@cd80cae64f9f635199170ad51af25df6f5541015`. The four copied canonical ancestor sources were compared directly against `lefttosolve2/open-math-agents@5c70424381b568311d4737d36992f205aa83d756`. All bytes, hashes, sizes, and declared imports agree. The full reduction chain reaches `FormalConjectures.GreensOpenProblems.«14»`; Formal Conjectures and its nine package revisions are pinned separately.

All nine Lean inputs are below 524,288 bytes. The inspected sources contain no `sorry`, `native_decide`, axiom declaration, unsafe declaration, or metaprogram execution command. The four prior accepted reduction receipts are original historical bytes, not new results. The pending proof has no fabricated accepted receipt.

## Driver and CI review

The first draft compared a fixed target and proof hash only with top-level request metadata. That gap is fixed: the final driver requires the exact expected lint identity, exact proof row and source hash, four fixed archive reduction hashes, and the complete nine-source allowlist. It also requires all eleven checker and policy inputs and verifies their Git identities against the pinned official checkout before inspecting their actual filesystem bytes. The trusted inputs are checked again after execution.

The workflow only responds to the assigned worker branch and explicit relevant paths, checks the repository and ref at job level, requests read-only repository access, does not persist checkout credentials, references no secrets, and performs no publication. Its action references, official checker commit, Formal Conjectures commit, and triggering evidence commit are pinned. Serial concurrency, a private runtime lock, subprocess limits, and a 75-minute job limit bound execution.

All inherited `OMA_*` variables are removed before setting only `OMA_FC`. The driver invokes the unchanged official checker with its normal filesystem staging. That checker provides the root-qualified exact statement guard and nonce/position-based axiom enforcement. The driver requires a successful checker exit, the original accepted verdict for the exact target, and the permitted axiom report before labeling the check accepted. Rejected and fault verdicts retain separate result states. Original sources, verdicts, logs, invocation records, hashes and before/after snapshots are preserved.

The builder's ten adversarial driver tests and its static lint, YAML and shell validation records were reviewed. Those fixtures and checks are explicitly labeled as static validation. The reviewer did not compile Lean or repeat the test suite. The local static lint omitted the optional `large_proofs.txt` file; the unchanged linter does not read it for this `type=step` target, and hosted CI pins and checks it.

## Explicit limits

The hashed bootstrap script downloads the current official elan manager. Its manager binary is not pinned, and the packet accurately discloses that limitation and records the manager version and install logs. Lean is fixed to release 4.33.1 and its reported compiler prefix `819816b2` is checked; this does not certify the checksum of the compiler executable. The mathematical package revisions and dependency manifest are checked before and after the proof run.

The hosted workflow has not executed as part of this review. Its actual result and resource availability remain unobserved. The pending lookup is recorded as HTTP 403 and eligibility remains unconfirmed. A successful hosted check would establish this leaf against the explicitly archived R2 chain; it would not itself publish or register that chain, solve the full root problem, establish an earlier-file claim, or mark work landed upstream.

Inspect the hosted run at its exact triggering commit and retain its actual evidence artifact. Publication still requires current canonical and pending checks, reconciliation of existing PRs after ambiguous responses, clean upstream-based submission preparation, and eventual canonical merge observation. This review authorizes no remote mutation and makes no publication claim.
