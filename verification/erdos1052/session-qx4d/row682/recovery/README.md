# Read-only reconciliation of row682 run49238259127

Session sess-20261214-0559-qx4d. This collector is inert and performs no
network access, Lean execution, Git mutation, or new proof dispatch.

The fixed run is49238259127, attempt1, job151478266150, activation
cdcb4f21cbe0a65d0e06c3c783770f45901c3658. The exact enabled request is bound by
SHA256028b3aea5ccee92bb541061a83ce55286f304fbb67d798c95625ae814c2999a3.
All original/helper, reviewed control, independent literal-contract and
unchanged accepted verifier bindings are fixed inside the collector.

Supply original terminal API JSON, full raw job log, and BOTH actual artifact
ZIPs. Do not substitute an API digest report for downloaded ZIP bytes.

```bash
python3 -I reconcile.py \
  --run run.json --jobs jobs.json --artifacts artifacts.json \
  --job-log raw-job.log \
  --prepared-zip prepared.zip --complete-zip complete.zip \
  --output fresh-reconciliation
```

Exact artifact identities observed after terminal success:

- Prepared16727593741:3562313bytes, SHA256510c13882b31540400d0d5225685865edb2cdc836f971cec1e07ee4b80e9f25b.
- Complete16726909607:9533226bytes, SHA256e2672afab18c28c4c717076a2a5bdd3ae534f22663394740e5487814ffdd6cb2.

The collector authenticates each ZIP against current supplied API identity,
size and digest, every original ZIP member body, both BEGIN/CHUNK/END streams,
compressed/uncompressed export envelopes, and every base64 file. Missing,
duplicated, reordered or altered evidence fails. Hidden workflow provenance
must actually be present; this workflow used include-hidden-files:true.

All authenticated UTF8 bytes are preserved under authenticated-prepared/ and
authenticated-complete/. Raw API JSON and the full original job log are also
retained. Binary native bodies are independently hashed directly from the
actual ZIP; all .olean variants, .ilean, .ir and .ir.sig parts appear in the
inventory. The original ZIP files remain caller-owned inputs.

The successful path requires the exact source graph, all original literal
position/accepted/closed contracts, complete terminal([],0), exact S+6modules,
S+23standard-only named axioms and2*S+15version/compile/kernel commands.
Original source/dependency bodies and all before/after source snapshots match;
no preparatory native object is reused by the proof project. Raw streams and
native object reports must match actual bodies. Successful metadata alone is
insufficient.

An authenticated failed run returns authentication_status=passed while
native_row_verified=false and preserves the actual failure and command prefix.
Missing or altered evidence returns authentication_status=failed and exit1.
The collector never labels an incomplete or failed proof as accepted.

Runtime evidence is deliberately separate: archive authentication, executable
hash checks, complete retained runtime inventory, Init .ir.sig entries, and
before/after producer checks are preserved. SDK executable/shared-library/Init
bodies are not inside these evidence ZIPs. Consequently the collector does
NOT claim independent hashing/replay of the runtime itself. It independently
hashes all actual project native object bodies and states this limitation.

The full H3/root/stock/publication boundaries remain false ornull; this
scope can establish only the exact original finite row682. (No other row is
being selected or claimed.)

Actual local Python AST/import checks and five bounded synthetic
transport/failure rejection cases passed. Those are software checks only;
the actual artifacts have not yet been run through this collector at commit
time. static-review.json records that distinction. Do not infer a proof
verdict from the synthetic tests.
