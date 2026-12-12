# Full D1 modular verification

This isolated adapter extends the authenticated two-sibling transport test to
the complete original D1 certificate. The accepted tiny implementation, its
requests, and its historical workflow snapshot remain unchanged. The existing
`harness/run.py`, environment setup, compiler flags, fresh kernel checker, and
allowed-axiom policy are reused without modification.

The plan assigns every one of the 1,694 original leaf modules exactly once to
16 fixed shards, following the frozen structural workload assignment. Each shard
compiles the same 13 accepted foundation modules and its own 105 or 106 leaves,
then an independently generated literal contract. Every source module and guard
receives strict compilation and fresh kernel replay; the named audit includes
the selected leaf declarations. A successful shard exports precisely its source
objects. Its guard and axiom-audit objects are excluded from imports to prevent
reserved-name collisions.

Each job first fetches the real frozen base commit. It materializes the exact
local derived source commit in that same `control` Git object store using the
reviewed archive materializer. The raw materialization command, report, workload,
and immutable script/request/payload bytes accompany the proof receipt. The
workflow never attempts to fetch the locally derived commit from GitHub and
never substitutes a different source tree.

The final job requires all 16 shard jobs to succeed. It records exact original
artifact IDs, sizes and SHA256 digests from that same run/control/attempt, then
checks each original ZIP before bounded safe extraction. It reauthenticates all
raw compiler/kernel/environment/source records and every exported object before
copying any import. All 13 shared objects must be byte-identical across shards.
The resulting exact union has 1,707 objects.

Final compilation covers the accepted four-row transfer module, all 55 branch
groups, the unconditional root assembly, the resulting four-row interface, and
an independently written literal donor/four-row contract. These 59 new modules
including the contract receive the same strict compilation and fresh kernel
gates. A fresh named-axiom audit follows, and every imported object is rehashed
after compilation. Only then may the final verdict state that the complete D1
support theorem passed. It cannot close the distinct registered E128 target or
assert an upstream stock result.

Raw receipts and objects are separate artifacts. Each downloaded ZIP retains
the reviewed 100 MB compressed and 512 MB expanded limits. The final object
artifact contains only the 59 newly produced objects; the 1,707 imports remain
in their authenticated shard artifacts. Failure paths independently upload raw
logs even when no successful object bundle exists. Missing or failed shards
reject final assembly, while `fail-fast: false` preserves unrelated progress.

The actual serialized imported/common/leaf byte totals are recorded before
final compilation. These totals are not memory measurements. The observed two
sample leaves do not establish full-tree peak memory or elapsed time. Every
compile and kernel command retains the 1,800-second limit; the actual full gate
must resolve the remaining resource risk.
