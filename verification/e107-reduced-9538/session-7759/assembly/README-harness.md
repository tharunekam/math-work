# E107 authenticated assembly gate

Session `sess-20261211-2243-7759` assembles the unchanged 990 semantic cases and
the existing Init-only literal H2 bridge. Original W9061580, W9061629, b95b,
92ea, a639 and all geometric, certificate and solver contributors retain their
credit. The existing 3823 source-coherent complement and semantic bridges,
da78/711e/82f0 evidence reviews, and do6v artifact authentication remain separate
historical products.

## Scope and immutable inputs

`inputs.json` pins the historical snapshot to
`fdee07216d7c3e2963aa9a13d48065ce57802b6a`, the original bank source to
`2c5ca191a5326ece13f334c262bce79f8d816863`, and the eight original artifacts to
run `48875883763`, event `7f4de5a3cebf18f726dabd28ffbdbf54434ecde3`.
All 144 staged Lean source files have exact byte lengths, SHA256 and Git blob
identities. The three new files are bound to the exact evidence commit used by
the hosted workflow. Historical files are read from a separate sparse checkout
of the immutable snapshot; no original proof, verifier or receipt is modified.

The verifier builds one package root. Unqualified common, prior and residual
modules keep their original names. `lemmas.*` modules occupy their corresponding
directories under that same root. `LEAN_PATH` contains only that staged root;
Lean's exact release supplies the standard Init modules.

## Authentication before reuse

The runner downloads the eight original ZIPs using `gh api` with the workflow's
`actions: read` token. Authentication and redirects are handled by GitHub CLI;
the verifier never sends a bearer header through curl, copies a token into a
storage URL, or logs response headers. The token is removed from every native
Lean process's environment. Downloads and their metadata are retained.

Each ZIP must match its exact original size and SHA256, file count and expanded
size. Extraction rejects unsafe paths, duplicate members and symlinks. The
original wrapper inventory and complete SHA256SUMS list are rechecked against
every extracted file. The gate then checks original plan/wrapper/driver bytes,
source and event identities, toolchain evidence, complete/module/command
receipts, raw stdout/stderr/resource streams, exact source bytes, object bytes,
and standard-only named axiom reports. The original command and module receipt
copies must agree.

The 55 common sources and every produced object companion must be identical
across all eight artifacts and match the prior authenticated report. The 36
residual modules must occur exactly once in the prescribed shards. **No reused
object is copied into the build root until all eight archives pass.**

The resulting reuse set is exactly 91 modules: common55 and residual01–36.
Original native passes for residual00/37 have receipts but no recovered object
bytes in the inspected packet, so those two objects are rebuilt.

## Fresh checks

The 53 fresh modules are compiled and independently replayed sequentially:

1. Residual00 and residual37.
2. The 38 unchanged prior182 modules.
3. Three unchanged complement modules, six semantic modules and the conditional
   `CompleteFromRemaining` bridge.
4. New `Residual808`, new `Complete`, and independent `Signatures7759`.

All compiler calls use `-j1 -s65536 -DElab.async=false -DwarningAsError=true`.
The three new sources additionally use `-DautoImplicit=false` and
`-DrelaxedAutoImplicit=false`. Historical source implicit-variable behavior is
preserved. Original inline `#print axioms` reports are parsed completely and
restricted to `propext`, `Classical.choice` and `Quot.sound`.

Each new object is replayed using the exact release's `leanchecker -v` on its
module. This checks each freshly built target over the authenticated imported
objects. It does not repeat `--fresh` replay of all imported declarations or
rebuild the 36 already authenticated residual proofs.

The final named audit requires exactly these six reports, in this order:

- `E107SemanticAssembly7759.remaining_refuted`
- `E107SemanticAssembly7759.all990_refuted`
- `E107SemanticAssembly7759.rows_false`
- `E107SemanticAssembly7759.literal_registered_H2`
- `E107AssemblySignatures7759.exact_all990`
- `E107AssemblySignatures7759.exact_literal_H2`

The signature source expands both the full semantic refutation contract and
the unchanged literal H2 statement. It introduces no remaining-case premise.
Wrapped axiom lists are accepted; missing, extra, reordered, duplicate,
unparsed or unapproved reports fail the gate.

## Running and retaining evidence

The parent session publishes `workflow.yml` unchanged at
`.github/workflows/swarm-e107-assembly-7759.yml`. Its dedicated push paths cover
only the new proof sources, signature, verifier, manifest and workflow. The
runner installs Lean 4.33.1 only after verifying the release archive SHA256,
then authenticates both compiler/checker binary hashes and the complete
version string. No Mathlib installation is needed for this Init-only packet.

From a runner containing the two checkouts and authenticated release:

```sh
python3 -I -u evidence/verification/e107-reduced-9538/session-7759/assembly/verify.py \
  --sdk "$RUNNER_TEMP/lean-4.33.1-linux"
```

Every attempt requires a fresh stage and a results directory without an earlier
receipt. Commands retain exact arguments, working directory, native search
paths, timestamps, exit status, elapsed time, peak RSS and raw stream hashes.
Fresh sources, objects and all produced `.olean.private`, `.olean.server` and
`.ir` companions are archived even after failure. Original ZIPs are retained
once; the 91 reused object files are not redundantly copied into the output
artifact. Their actual bytes remain recoverable from the hash-bound original
ZIPs. A final manifest binds all output files.

The expensive processes run one at a time. Residual00 previously reached about
6.23 GiB RSS, so the verifier does not impose the unrelated older 3500 MiB heap
cap. Each native command has a bounded timeout. Reuse avoids the expensive
repeat of the complete common/residual bank; roughly fifteen minutes is an
execution goal, not a claimed measurement of this new assembly. The workflow
allows 45 minutes so resource variance produces a preserved attempt rather
than an undocumented truncated run.

## Acceptance boundary

Success is `PASS_AUTHENTICATED_INIT_ONLY_ASSEMBLY`. Every receipt retains
`stock_verdict: null`, `canonical_parent_imported: false`, and
`fresh_all_imports_replayed: false`.

This packet proves the research theorem over the existing literal Init-only
projection when the hosted gate passes. It is not genuine canonical Mathlib
import verification, official checker acceptance, upstream publication, or a
claim to have closed the root Erdős problem. Those remain separate gates.
