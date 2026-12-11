# Bounded H3 cell verification

Session: `sess-20261211-2240-ced9`.

This directory prepares a pure Lean verifier for exact packed cells of
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3`.
It does not itself prove the registered H3. The four-row pilot is activated by
`request.json`, pinned to the immutable source commit and manifest recorded there.
The active workflow is `.github/workflows/erdos1052-h3-ced9-cells.yml`; the template
here preserves its reviewed source. A full-table run has not been requested.

## Packet contract

Commit the immutable source packet first, under an owned directory such as
`lemmas/E1052H3Ced9/packet`. Put `manifest.json` beside the Lean sources. Each
module's path is its Lean module name with dots replaced by `/`, followed by
`.lean`. List modules in dependency order. Imports must be plain one-module
`import` lines. Imported local modules must appear earlier in the manifest;
external imports are restricted to the exact compiler's `Init`, `Std`, and `Lean`
libraries. Mathlib is not downloaded or used.

The source graph must include the unchanged inherited `PureNumericDefault.lean`:

* SHA-256: `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.
* Size: 350,975 bytes.
* Historical Git blob: `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`.
* Original e6b4 source receipt input revision:
  `d58c317564e837dbbca3de37f97ec78e02114730`.

The driver extracts all 849 ordinary and 73 six-hole literal rows and packed
certificates from these exact bytes. Each requested row's original index, base,
and certificate must match those arrays. This protects the mathematical input
when optimized auxiliary computations are added.

Manifest shape (replace all illustrative values with actual source identities):

```json
{
  "schema_version": 1,
  "session_id": "sess-20261211-2240-ced9",
  "target": "Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3",
  "modules": [
    {
      "module": "PureNumericDefault",
      "path": "PureNumericDefault.lean",
      "sha256": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
      "imports": ["Init", "REPLACE_WITH_COMPLETE_EXACT_IMPORT_LIST"]
    },
    {
      "module": "Cell12329",
      "path": "Cell12329.lean",
      "sha256": "REPLACE_WITH_ACTUAL_SHA256",
      "imports": ["PureNumericDefault"]
    }
  ],
  "rows": [
    {
      "id": "ordinary-REPLACE_INDEX-12329",
      "mode": "ordinary",
      "original_index": 0,
      "base": 12329,
      "certificate": "0xREPLACE_WITH_EXACT_ORIGINAL_LITERAL",
      "module": "Cell12329",
      "theorem": "Cell12329.accepted"
    }
  ]
}
```

Each row theorem must have the original type
`WitegNumericInstructions.test .<mode> <base> <certificate> = true`. A fresh
generated theorem checks that type by applying the public result, followed by
named transitive axiom reports for both declarations. The generated theorem is
also replayed with the independent `leanchecker`. The only permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

The manifest may contain a four-row pilot packet; set `expected_counts` to that
packet's exact ordinary/six-hole split. A later full packet uses 783 ordinary and
72 six-hole rows, after independently reconciling the exact remaining inventory
against the inherited 65-plus-two results and any new accepted cells. Count
matching alone is not a claim that the packet is the whole remaining inventory.

## Activation sequence

1. Complete the source packet and review its exact mathematical inputs. Commit
   and push it on the shared problem branch using the normal ownership protocol.
2. Put that immutable commit, its packet directory, and the SHA-256 of its
   committed manifest in `request.json`. Start with `mode: "pilot"` and
   `enabled: true`. Pilot mode checks only the first four manifest rows, one per
   shard. A four-row packet is supported.
3. Claim the exact active workflow path in the swarm ledger. Copy
   `workflow.template.yml` to `.github/workflows/erdos1052-h3-ced9-cells.yml` and
   push the activation commit. This template reacts only to its own active file
   and `request.json` on the shared E1052 branch.
4. Reconcile the resulting workflow run by its exact head SHA. Do not send a
   second activation after an ambiguous response without checking existing runs.
5. Authenticate the pilot artifacts. Change to `mode: "full"` only after the
   optimized method's real compiler and kernel costs have been measured. Full
   mode assigns rows round-robin to 24 shards, with at most 12 jobs running at a
   time. Every shard handles at most 40 rows in four serial blocks of ten.

The template also declares `workflow_dispatch`, but the current GitHub connector
has no dispatch tool. A workflow existing only on the problem branch is reliably
triggered by the scoped push rule. No dispatch or push has been performed by the
preparation agent.

## Bounds and evidence

Every proof job has a 60-minute GitHub Actions timeout and a 45-minute internal
work deadline, leaving time to preserve evidence. Every command has its own
timeout, at most 300 seconds. Compilation uses `-j1`, `-M3500`, synchronous
elaboration, and warnings as errors. `LEAN_NUM_THREADS=1` is set for both the
compiler and the independent checker.

The driver samples resident memory every 50 milliseconds and terminates the
process group when the sample exceeds 3,500 MiB. Compilation additionally has
Lean's own `-M3500` limit. The checker has no corresponding CLI memory flag. The
sampled RSS threshold is not a kernel cgroup hard limit and may be exceeded
between samples. A 3,500 MiB virtual-address limit was tested and rejected because
the stock checker reserves large thread stacks at startup; it failed before any
proof was checked. No address-space cap is misreported as a successful replay.

The exact release archive is verified before extraction:

* Lean 4.33.1 Linux archive SHA-256:
  `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
* Lean commit: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

The driver writes each command's exact arguments, exit code, elapsed time,
sampled RSS peak, limits, and SHA-256 of both complete output streams. Every
accepted module includes its actual source and native facets, source identity,
dependency hashes, and separate compiler and kernel receipts. Checkpoint bundles
carry a member index with sizes and SHA-256s. Checkpoints upload after every ten
rows, including partial failures, and final diagnostics upload with `always()`.
The last job step fails if any assigned row remains unverified.

`collect.py` independently authenticates bundle membership, all raw hashes,
source and dependency identities, exact command records, original-type guards,
named axiom reports, and actual native objects. It rejects mixed workflow runs,
missing hosted run IDs, and missing release receipts by default. Local harness
tests require the explicit `--allow-local-smoke` option and are labelled
`local-smoke` in their output.

```bash
python3 -I verification/erdos1052/session-ced9/hosted/collect.py \
  --request verification/erdos1052/session-ced9/hosted/request.json \
  --input exact-source-checkout \
  --artifacts downloaded-checkpoint-directories \
  --out authenticated-cells.json
```

The collector reports packet coverage. It always reports `stock_verdict: null`
and `whole_H3_proved: false`; the complete registered proof still needs assembly
and the original official checker.

## Local harness replay

`smoke/receipt.json` binds a complete successful local test of the final driver
and collector. It uses the already proved ordinary row 11621, original index
311, so this test discharges no new remaining row. All six commands passed:
the inherited verifier, the row theorem, and the generated original-type guard
each compiled and independently replayed. The collector authenticated all 30
checkpoint members. `smoke/fixture.bundle` preserves the exact local Git commit
used for source binding; `smoke/block-0.tar.gz` contains actual source/native
objects, command logs, and member hashes. Its provenance is explicitly local,
not a hosted-release acceptance.

The prepared final-checker sequence is in [stock-route.md](stock-route.md).

## Observed Actions access

Read-only audit on 2026-12-11 UTC:

* GitHub repository metadata reports push and admin permission for the connected
  `tharunekam/math-work` account.
* Existing workflow `erdos1052-h3-e6b4-linked.yml`, ID `447850876`, is active.
* The connector exposes workflow reads, artifacts, job logs, and reruns, but no
  workflow-dispatch action.
* The connector rejects `GET /actions/permissions` as outside its supported
  endpoint family. Repository-level Actions policy has therefore not been read;
  it is not inferred from repository admin permission.

The template follows the existing fleet's read-only token permissions and pinned
checkout/upload actions. It does not change repository settings.

## Sources

* [Prior pure linked replay workflow](https://github.com/tharunekam/math-work/blob/main/.github/workflows/erdos1052-h3-e6b4-linked.yml).
* [Prior table-shard workflow](https://github.com/tharunekam/math-work/blob/main/.github/workflows/erdos1052-stream-table-324f.yml).
* [Pinned independent checker implementation](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean).
* [Pinned runtime thread setting](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/runtime/object.cpp).
