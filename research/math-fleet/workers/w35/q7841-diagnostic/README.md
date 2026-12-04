# Bounded q7841 diagnostics: first four checkpoints

This packet isolates four small source files after the full candidate's two
runner shutdowns. It changes no shared verifier file, production proof, checker
revision, Formal Conjectures revision, compiler pin or canonical staging command.

## Publication mapping

Copy `workflow.yml` to
`.github/workflows/math-fleet-w35-q7841-diagnostic.yml`. Copy `run.py`,
`telemetry.py`, `manifest.json`, `signatures.json`, `origin.json`, this README and
the four `sources/*.lean` files to
`research/math-fleet/workers/w35/q7841-diagnostic/` with the same names/layout.

The workflow is restricted to `tharunekam/math-work:research/math-fleet/w35`, has
read-only contents permission and uses the existing pinned checkout, artifact and
Lean-installer revisions. It executes these checkpoints:

| Stage | Content | Proof status before this run |
| --- | --- | --- |
| S00_conditions | The exact seven shared Bounds and Conditions lemmas | Bounds previously accepted; all seven checked together here |
| S01_cheap | Exact shared lemmas, three abundance leaves and the inexpensive upper leaf | Diagnostic candidate |
| V51_norm_num | Shared lemmas plus node51 with only the two large-prime C/D proof tactics changed to membership cases and `norm_num` | Separate diagnostic variant |
| V51_fast | Shared lemmas, two exact Boolean/forall bridges and node51 using bounded primality and structural finite enumeration | Separate diagnostic variant; full source hash recorded in origin metadata |

S00 must pass and its artifact upload must succeed before the other three stages
run. Each later stage is independently attempted even if its sibling diagnostic
fails; the collection step fails unless every selected stage is checked. A
separate artifact is uploaded after each attempted stage before the next starts.
The fast variant runs fourth even if an earlier bounded sibling fails, provided S00 passed and uploaded. Stress slices and the full candidate are absent from this initial workflow.

## Unchanged checking semantics

The adapter verifies the recorded hashes of `helper_verify.py` and `verify.py`
before importing them. It invokes the same `helper_verify.main` engine with a
small source profile. Every declaration receives a fixed full-forall type guard
and the existing positioned transitive-axiom audit. The allowed axioms remain
only `propext`, `Classical.choice` and `Quot.sound`. All original source,
compiler/runtime, ancestor, canonical-tool and configuration checks remain active.

`origin.json` records exact theorem-block hashes and ranges from the frozen
350,978-byte source with SHA256
`87b636d09be2f941e749bd94768ebf783cfc4b2905e881755301503b91283c31`.
S00 and S01 are byte-identical to the reviewed extracted files. V51 is built
from that exact S00 prefix and the separately reviewed NormNum fragment.
Its theorem signature and all finite G enumerations are unchanged. Fixed expected
types were captured from the original frozen source during preparation, not
inferred from a candidate at verification time.

## Progress, resources and clean bounded termination

The instrumentation calls the original `verify.invoke` implementation. It passes
through the compiler command, working directory and environment, while reducing
only diagnostic candidate compilation timeouts from 1,800 to 300 seconds.
Setup commands retain their original timeouts. Original source and proof terms
are untouched.

Every invocation announces its exact command and start/completion. New stdout
and stderr are streamed with identifying prefixes; full untruncated logs remain
on disk. Live previews are capped at 2 MiB per invocation, while ten-second
heartbeats continue. Half-second snapshots record only this diagnostic process
and its descendants, RSS/peak RSS, host and cgroup memory, memory events, load and
available disk. They are written immediately to JSONL and a latest-state receipt.

Each candidate compilation receives an RSS ceiling equal to the minimum of
3 GiB, 55% of observed host/cgroup capacity and 70% of available host memory.
If sampled descendant RSS exceeds it, the monitor sends SIGTERM only to its own
invocation's child process group, followed by SIGKILL after two seconds if
necessary. The original invoke handles the 300-second timeout and records exit
status 124. Either bounded termination leaves the slice unverified and preserves
its source, commands, streamed evidence and partial compiler logs. SIGTERM and
SIGINT received by the diagnostic driver are also recorded; no handler retries
or defeats runner shutdown.

## Warm runtime between checkpoints

Each slice runs the original engine in a fresh Python process and a separate Lean
process, so previous large proof terms do not remain in Lean memory. After a
normal engine return, the adapter restores only `lakefile.toml` from its exact
pinned Formal Conjectures Git blob. This is allowed only if it is the sole tracked
change and its current bytes equal that stage's archived generated configuration.
Any unexpected tracked modification aborts cleanup. Before/after hashes and the
restoration method are recorded. Compiled caches remain available for the next
stage, whose original clean-start/runtime checks execute again.

All receipts keep `official_checked`, `target_complete` and `full_q7841_checked`
false. `SLICE_CHECKED` requires compilation, every exact type guard and every
axiom audit to pass. `UNVERIFIED` includes proof errors and diagnostic resource
termination. Successful slice diagnostics do not certify the full q7841 helper
or the H1 catalogue target.
