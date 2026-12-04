# Bounded complete kernel refutation of the original northwest catalog

This packet requests Lean kernel verification of all 19,836 positive additions
in the exact original catalog LRAT trace. Its final theorem is:

```lean
Packing35.CatalogRupCore.Impossible
  Packing35.CatalogRupReview.catalogDB 56519
```

The result concerns the concrete catalog CNF. The physical packing interpretation
and the official A214294 target remain separate obligations. All official target,
publication and lease flags remain false.

## Verified baseline and reuse

The prerequisite first-eight and longest-hint probes passed in run
47405204675 at commit 11d05b8c7337e60e56504abecbd3c007f1759811. The exact receipt
has SHA256 e72955d82779adf99dfe57bce0b62b109c352c34fa158fc63b637a4b4b0b0364
and 19,746 bytes. All twelve required axiom reports passed. Both concrete
probes depend only on propext.

The artifact is fixed by ID 15878942896, size 69,577,286 bytes, and archive
SHA256 0877018afcee963ef87d64b567173ba3eb3dac56163d9d74b5539a8746249c16.
The independently reviewed artifact contains nine plain .olean objects, without
private/server companions. This packet reuses its eight core, wrapper, data,
database and probe objects. The prior audit object is not reused.

Every inherited file is compared with the pinned integrity manifest. Each
inherited object's source, compiler/dependency pins, accepted prior receipt and
object digest are checked again. Copied evidence is explicitly recorded as
`reused_verified`, with `fresh_kernel_compilation_performed: false` and its prior
run/job/receipt identity. This avoids recompiling the input table, which took
106.88 seconds, and approximately 197 seconds of total prior compilation.

`run_hosted.py` is the unchanged, hash-checked probe runner used for common
source-policy and project-integrity functions. `run_full.py` is the entry point
for this request. It pins the complete request by SHA256 and implements the new
reuse, pilot, scheduling, assembly and receipt logic.

## Full source and theorem coverage

`build_certificate.py` is the unchanged hash-pinned base generator.
`build_full_certificate.py` invokes its bounded `--mode all --chunk 256 --group 8`
configuration and adds one independently named pilot.

The source generation verifies the original archive and both member hashes,
replays the exact positive trace in Python, and checks every packed-entry
roundtrip. The full request pins every generated source byte hash, all imports,
all declared theorems, the 78 chunk intervals, the 10 groups and the final empty
clause. Python reproduction establishes source identity, not kernel acceptance.

There are 20 modules and 92 audited declarations: twelve inherited declarations,
one pilot, 78 chunk theorems and the final refutation. All 19,836 additions are
covered, with the final dense empty-clause index 76354. The final source composes
the checked intervals using the already proved scan_append theorem.

## Measured resource gate

The previous first-eight probe took 1.00 second and the single 1,186-hint probe
took 3.80 seconds. The full trace has 1,183,030 hints.

The first fresh computation is the heaviest 256-step chunk, starting at addition
offset 16384 / dense row 72903. It has 35,674 hints and includes the longest chain.
Its cap is 180 seconds. The runner records its actual elapsed time and sampled
peak RSS before considering the remaining work.

The runner derives each group's cap from the pilot, proportional to exact hint
count, multiplied by 1.25, with a 15-second startup margin. Caps are at least
60 seconds and never exceed 720 seconds. A two-worker cap bound and the pilot's
memory measurement must fit the remaining budget; otherwise the groups are
skipped and the request fails closed. Timing is never treated as proof evidence.

Accepted plans run at most two independent Lean processes, each with one worker.
Groups are queued by decreasing hint count. One failure does not suppress
independent diagnostic results; the final assembly is blocked if any required
group failed. Every process records its actual wall deadline, configured cap,
exit status, elapsed time, peak RSS, logs and object hash when successful.

The offline container has a total 6 GiB / 2 CPU limit. The compiler budget is at
most 2,700 seconds, including separate 120-second reserves for final assembly
and the audit. The shell reduces this budget if setup consumed its overall
3,300-second deadline, preserving time for postchecks and receipt generation.
No uncapped worker or full-trace fallback is invoked.

## Evidence and execution

The workflow uses read-only repository and Actions permissions. Its scoped token
fetches only the fixed prior artifact; the temporary storage request receives no
authorization header. Lean compilation runs without network access and with
read-only input/runtime mounts.

The new artifact preserves the exact generated Lean sources, original certificate,
inherited receipt/ledger/checker sources, copied inherited objects, fresh objects,
compiler JSONL/stderr, measured pilot plan, deadlines, integrity checks and the
fail-closed receipt. The finalizer emits the exact receipt's SHA256, byte count
and Base64 in the job log.

The complete audit permits only propext, Classical.choice and Quot.sound.
Every required report must be present exactly once. A partial compilation,
partial audit, rejected pilot plan or changed inherited object never counts as
a successful concrete refutation.

`STATIC_REVIEW.json` records actual source regeneration, request-contract checks,
runner scheduling checks and fail-closed checks performed before launch. It
explicitly makes no new Lean compilation claim.

The parent worker commits this packet and the matching
`.github/workflows/c3333-catalog-full-rup.yml` to the designated verification
branch. `replay.yml` is an identical workflow copy. No ref, workflow launch,
publication intent, PR or target-lease mutation is performed by this packet.
