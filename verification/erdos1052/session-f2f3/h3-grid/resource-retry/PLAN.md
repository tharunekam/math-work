# Bounded H3 memory pilot — read-only assessment

Session: `sess-20261211-2242-f2f3`. This document is a plan, not an implementation,
launch authorization, accepted theorem, or stock verdict. No original source,
request, workflow, driver, resource default, or failure record is changed.

## Observed failure and exact first pilot

Run `48903108619`, attempt 1, shard 11 accepted 22 of its 35 assigned rows.
The other 13 were stopped by the original driver's explicitly recorded RSS
guard: every command has `exit_code=-15`, `memory_limit_hit=true`,
`timed_out=false`, and empty stdout/stderr. Their sampled peaks range from
3,584,844 to 3,586,812 KiB against a 3,584,000 KiB limit. Elapsed times range
from 10.660895 to 11.230879 seconds. These receipts establish guard-triggered
termination; they do not establish an operating-system OOM or a failed
mathematical proposition.

The first pilot should replay exactly this one unaccepted row:

| Binding | Exact value |
|---|---|
| Packet row index | `539` |
| Original frozen table index | `334` |
| Row ID | `ordinary-334-12113` |
| Module | `CellOrdinary12113` |
| Theorem | `E1052H3Ced9.Remaining.Ordinary12113.accepted` |
| Source SHA-256 | `174bdd9b508ed9c685cbf564da845842a323bff3d6b3ff2d8e658e1a14adb892` |
| Original sampled peak | `3586672` KiB |
| Original command time | `10.920602` seconds |
| Immutable source commit | `61fa3e91347285df3e135ed9ecc204f34b9a0f56` |
| Source directory | `lemmas/E1052H3Ced9/remaining` |
| Full manifest SHA-256 | `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04` |
| Original driver SHA-256 | `edc1a7def0265141d1aa27c6a5b3159e842890af9d3bb407d96e250808d98045` |
| Original full request SHA-256 | `d555537ab9bc18832842e6badd56e0614680971aee244bf5ff28979d938e2357` |
| Original harness commit | `9eee0c6a668a7fce60dcb20dd825661bd184fa5c` |
| Shard 11 block 3 raw archive SHA-256 | `0af3733aa4a9dbd96ed796a05a0c01e675e08c7650fea524631d065469d780e3` |

The packet index and original table index are different and must both remain
bound. The complete literal certificate is already in that immutable manifest;
the retry must read and compare those exact bytes rather than transcribe it.

## Resource recommendation

Use one `ubuntu-24.04` job, one row, and one Lean thread, with a **5000 MiB
Lean heap limit and a separate 5500 MiB sampled RSS limit**. Preserve the
original 50 ms sampling interval, 300-second command timeout, and 2700-second
job budget. This is a bounded first measurement, not a claim that every failed
row will fit. Do not launch a full failed-subset retry until this pilot produces
its own complete authenticated result.

The existing driver conflates both limits at 3500 MiB and embeds `-M3500` at
both module and audit compilation sites. A separate driver copy should change
only the new resource constants and those two corresponding command arguments,
plus the narrowly required failed-row selection/binding support. The original
driver and request remain untouched.

The pinned upstream `tools/batch_check_yml.py` at
`53bf711a4b57effd9b55e65033a669350c8a3fb5` sets `CHECK_MEM = "6G"` for one
stock check's cgroup. The suggested research process limits leave room beneath
that nominal envelope; per-process RSS is not equivalent to total cgroup
accounting, and this pilot cannot certify compliance with a later stock run.

[GitHub's official runner reference](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
was checked on 12 December 2026. It specifies four CPUs and 16 GB RAM for
standard public-repository Linux x64 jobs using `ubuntu-24.04`. The original
job log identifies that label and image `ubuntu24/20261129.29`, but does not
record actual available memory. Therefore the pilot should archive selected
host facts before any proof process starts: `/proc/meminfo`, current cgroup
memory limit/current usage/events where present, CPU count, runner OS/arch,
and exact Lean release identity. Do not dump the complete environment. If the
observed effective memory limit is lower than the intended process budget and
necessary runner overhead, record an environment failure without starting Lean.

## Immutable selection and unchanged proof gates

The existing `mode=pilot` selects packet indices zero through three. It cannot
select index 539. Also, the archived `original-harness/request.json` is the
historical four-row pilot request, not the full request used by this run.

After ownership is extended, create a new driver copy and new workflow under
the new retry scope. Retain the original full 842-row manifest and all existing
source validation: its expected counts are 772 ordinary rows and 70 six-hole
rows. Supply a separate immutable failed-subset manifest that includes the
original run/attempt/shard, artifact and raw archive hashes, packet index, row
ID, original table index, full certificate, module name, theorem names, source
digest, original failure-log digests, and retry resource policy. For the first
pilot that subset contains only index 539. Validate every field against the
original full manifest and reject duplicate or already accepted indices.

The new state binding must include the subset-manifest hash and both resource
limits, in addition to the existing source, request, toolchain, harness, run,
and attempt bindings. Do not resume a failed old state under a new budget or
merge old and new receipts into one command record.

Compile only the selected row and its required `PureNumericDefault` dependency.
Checking full-manifest source identity is required; re-running accepted row
proofs is not. Preserve all original acceptance gates:

- The exact original source hash and committed Git object checks.
- Strict compilation, one thread, existing asynchronous elaboration setting,
  and warnings as errors.
- Independent `leanchecker -v` module replay and its required replay marker.
- The original guard theorem whose type is exactly
  `WitegNumericInstructions.test .ordinary 12113 <original certificate> = true`.
- The same explicit named axiom audit, allowing only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Independent replay of the guard module, captured source/object hashes,
  complete command lines, raw streams, exits, timings, and memory samples.

Use a unique concurrency group and `contents: read`, with the existing pinned
checkout/upload actions and authenticated Lean installer. Restrict push
activation to the new workflow and an explicit new launch file. The first
matrix has one job, runs block zero only, then finishes and uploads all receipts
even on failure. It must not replace or cancel the ongoing original grid.

## Expansion and accounting

Only after successful authentication of the pilot should a new immutable
failed-subset snapshot be formed from the complete original run. Select actual
resource failures whose exact original rows are still unaccepted; do not
infer failure from a missing or unfinished artifact. Shard 11's presently
authenticated failed indices are:

`539, 563, 587, 611, 635, 659, 683, 707, 731, 755, 779, 803, 827`.

Use the same resource policy for the next bounded subset if the pilot supports
it. A second guard hit, timeout, compiler error, or OS OOM remains a failure;
there is no automatic unbounded memory escalation. Never rewrite original
failures as successes. A later accepted retry is a new receipt linked to the
old failure. Even successful cell replay does not establish full H3 assembly,
the registered theorem, or an official stock verdict.

## Evidence read

- `original-harness/check.py`, byte-bound by the original run's state binding.
- Original full request and workflow from harness commit `9eee0c6a...`.
- `run-48903108619/shard11-failures.json` and its authenticated raw block 3.
- `run-48903108619/job-150399041872.log` for runner-image identification.
- Pinned upstream `tools/batch_check_yml.py` for the stock cgroup setting.
- The official GitHub public-runner hardware reference linked above.
