# Open math research recovery

Private starter snapshot, 2026-12-02. This is a **partial recovery**, not the complete original research checkout. It preserves available artifacts without changing their contents. It is not a canonical submission, a new Lean verification, or a claim of prize recognition.

## Recovered material

- `research/shallit/`: two historical archives expanded for review, including exact checks, independent reviews, and previously checked Lean components. Their source bytes and both archive manifests were validated during recovery. The original ZIPs are retained in `archives/`.
- `research/suranyi/supplements/`: exact arithmetic scripts for strictly positive-definite infinite families. They are not the original frozen Lean proof and do not inherit its verification receipt.
- `tools/recover_suranyi_handoff.py`: existing read-only exporter for the original frozen 19-file Suranyi packet, if the original checkout becomes available.
- `STATE.json`: recorded milestone and missing-artifact ledger. Prior verification statements are from the original handoff, not new compiler runs.

## Two targets

### Masoumi's matrix Suranyi inequality (Conjecture 3)

Source: https://mathoverflow.net/a/499436

For all integers m >= 2 and N >= 1 and complex Hermitian positive semidefinite matrices A_i, the conjecture asserts

`Re tr[(sum A_i)(sum A_i^(m-1))] <= (m-1)sum Re tr(A_i^m) + m Re tr(A_1 ... A_m)`.

The ordered product is literal; there is no normalization. The original handoff records a complete exact disproof with m=8, N=2, six copies of X=diag(11,14), followed by Y=[[4,6],[6,9]] and Z=[[4,-6],[-6,9]]. Y and Z are outer products of (2,3) and (2,-3), respectively, so they are positive semidefinite over C; X is positive definite. The exact recorded LHS is 84,884,860,624 and RHS 84,833,626,648. The difference is 51,233,976 > 0. Original standalone Lean and local reference checker passed per handoff, but their exact files are missing here. Do not claim fresh verification or publish a stale open-problem proposal for an already refuted problem. Recover the frozen packet, or explicitly transfer ownership and rebuild a source-faithful proof with fresh receipts. Use a maintainer-approved route for an unregistered resolved result.

### Shallit's integer Hankel determinants (GBP 50 published offer)

Source: https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf (Problem 9)

For the fixed point beginning 1 of 1->12, 2->23, 3->14, 4->32, determine whether det(a[k+i+j]) is nonzero for all k>=0, n>=1, 0<=i,j<n. An exact singular example would settle the full question negatively; a positive proof must cover every shift and order. The recovered Lean components and finite computations do not solve the conjecture. The original full research checkpoint is missing. No prize is known awarded.

## Working and publication rules

1. Keep this repo private and use it for durable snapshots, independent branches, source hashes, exact logs, and checkpoints. A Git repo stores files; a Lean runtime and long-running research environment still need to be provisioned separately.
2. Preserve the original artifacts. New versions receive new hashes and corresponding verification receipts. Never label historical checker logs as checks of modified sources.
3. This snapshot is not a lease or claim. Historical coordination files in the archived early checkpoint are **read-only evidence**; they may have stale owners, deadlines and candidate worker IDs. Do not execute them or use them to mutate a shared branch.
4. Coordinate ownership explicitly with the original root and sole shared writer. No duplicate research, credential changes to circumvent throttling, or shared writes without fresh protocol, collision, fencing and readback checks.
5. Keep mathematical resolution, Lean kernel check, local reference checker, official CI, canonical registration, submission, merge, and prize adjudication separate. A private merge is not canonical acceptance.
6. Submit full, reviewable results only through the current permitted canonical route. Do not self-review or manufacture a registered problem slot.

Run `sha256sum -c SHA256SUMS` from the root to verify the source-bound recovery manifest. No Lean job or network request was run during this packaging operation.

## Recovery commit handoff

`HANDOFF.md` is the execution prompt for the next agent, with exact targets, coordination safeguards, publication routing and prize verification. `MISSING_ARTIFACTS.md` binds the important references to the unavailable original proof and later checkpoints. The original starter manifest is preserved as `ORIGINAL_STARTER_SHA256SUMS`; the current `SHA256SUMS` covers all files in this recovery commit except itself. This local checkpoint can be restored from the delivered Git bundle; no remote push is implied.

The unmodified original starter ZIP is also retained in `provenance/open-math-research-starter.zip`. Its 68 original manifest entries were checked before the handoff README and state ledger were updated. Use its own manifest for that historical snapshot.
