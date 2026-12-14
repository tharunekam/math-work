# Exact row679 and row681 hosted verification

This controller is restricted to the two row scopes atomically claimed by
`sess-20261214-0603-7a76` at
`3d0821b74d88388bc774a49d5e9c8327390ce3a3` in
`tharunekam/math-work`. It proposes complete cursor data and then requires
the unchanged canonical verifier to compile and independently replay every
source module, including literal external theorem contracts.

| Original manifest row | Mode | Width | Original position | Search exponent | Initial depth | Certificate cutoff exponent |
|---|---|---:|---:|---:|---:|---:|
| 679 | sixHoles | 19477 | 58 | 53 | 55 | 54 |
| 681 | ordinary | 7177 | 149 | 53 | 55 | 48 |

The two metadata files preserve historical planning records byte for byte.
Their original status fields are historical observations. Current ownership
is the separate claim commit above and its ledger/claim records.

## Exact inputs and theorem types

The original source commit is
`61fa3e91347285df3e135ed9ecc204f34b9a0f56`. Immutable input routing, Git blob
IDs, byte lengths where recorded, and SHA256 digests are bound by
`source-origins.json`, `row-specs.json`, and the reviewed controller pins.
The three frozen Init-only dependencies retain their original bytes and
credits. The original Witeg/d425/324f/ced9 sources, f2f3 residual composition
and adapter, and session7a76 full-cursor segmentation attribution are retained.

`Row679Contract.lean` and `Row681Contract.lean` come from an independent
reviewer. Their three theorem types repeat the original position lookup,
literal certificate acceptance, and semantic closure statements. Candidate
declarations appear only on the proof right-hand sides. The wrapper checks
the exact immutable contract hashes again in each canonical source manifest.

## Generation and proof boundary

The generator is untrusted. It records every pending item, its depth, every
state field, and the complete remaining instruction code. It continues
while work remains, including when the code has become zero, and accepts
only the terminal cursor `([], 0)`. A cap of 4096 actual actions produces a
generation failure if exceeded. It cannot make an incomplete trace pass.

The original encoded instruction counts are 711 and 726. Those counts do not
fix the number of actual worklist transitions. Segments use at most 16 actual
actions, and the final segment uses its measured positive consumption. A
one-action terminal probe records every cursor in the final segment to
distinguish actual work from unused fuel. The wrapper independently checks
the packed-digit expansion, all remaining-code quotients, complete initial
cursor, cumulative consumption, nonempty preterminal frontiers, and exact
terminal cursor. These checks bind the proposed data; the subsequent Lean
kernel checks establish its mathematical validity.

For an actual segment count N, the canonical inventory is exactly:

- N+6 source modules: three frozen dependencies, full cursor constants,
  N transition proof modules, final assembly, and the literal contract.
- N+23 named axiom reports: all 14 dependency lemmas used by the adapter and
  composition layer, the two initial/cutoff lemmas, every segment theorem,
  residual closure, the three candidate endpoints, and the three independent
  contract endpoints.
- 2N+15 commands: compiler version, strict compilation of every module,
  separate normal native replay of every module, and compilation/replay of
  the named axiom audit.

The canonical verifier constructs a fresh source-only snapshot. Preliminary
generator objects are never the objects accepted by this gate. Sources are
audited for unapproved declarations or tactics; named axiom reports must
contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Unchanged runtime and verifier

`runtime_bootstrap.py` is byte-identical to the already reviewed bootstrap
Git blob `37c79cd5f97eb1cbe8c78ce2701f7e64eaa4cbbb`, SHA256
`fd857fbeaa40e37bc6b0c49f944a0dde7146748cea9bf1dc55aa69c27b883c66`.
Only its inert helper functions are used; its old 643/646 main routine is not
executed.

The bootstrap extracts the exact verifier and runtime-manifest members of
the successful row607 evidence archive at
`2720d3065a95c307b12881611da3eccd16d95012`. The archive itself is hashed before
reading those exact members. Runtime files are reconstructed from the
genuine official Lean 4.33.1 release and checked against the complete pinned
runtime inventory before proof execution.

- Verifier SHA256:
  `d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044`.
- Runtime manifest SHA256:
  `58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a`.
- Official release SHA256:
  `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
- Lean compiler commit:
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

Every Lean command keeps the established limits: one thread, trust 0,
asynchronous elaboration disabled, warnings as errors, 3500 MiB memory and
300 seconds wall time. Native replay is ordinary per-module
`leanchecker -v`, without any claim that `--fresh` was used.

## Sequential execution and failures

The single job runs row679, then row681. Each row has a 7200-second outer
budget; this never increases an individual command's 300-second cap.
The reviewed process-tree cleanup captures descendant processes even when
the verifier starts Lean commands in separate sessions. An outer timeout is
unconditionally a failure, including a completion/timeout race.

Every row failure is preserved. The second row runs after a failure only
when no owned process survives cleanup. Any failed or incomplete gate keeps
the overall workflow red. A completed generated trace, successful emitter,
or partial compilation has no acceptance status by itself.

## Credentials and durable evidence

GitHub credentials are available only to the controller's immutable input
retrieval and the separate receipt publisher. Lean processes receive a
whitelisted environment without credentials. Official public release
requests carry no authorization header.

The shared packager preserves the complete source snapshots, generated
objects, stdout/stderr, resource samples, manifests, command arrays, failure
receipts and wrapper receipts in a hashed archive. All generated Lean
sources, including canonical audit sources, are additionally copied into a
directly readable Git subtree. Readable logs and manifests remain available
without downloading the archive.

The publisher stages only this unique directory:

`verification/erdos1052/session-7a76/rows679-681/hosted/runs/run-<id>-attempt-<attempt>`

Every nonforced push is immediately preceded by `git pull --rebase`; retries
preserve peers' unrelated work. A successful push is followed by a remote
fetch, ancestry check, and exact owned-subtree readback. The job never edits
`SWARM_STATE.md`. Root reconciles the actual receipts and releases claims.

The workflow listens only for its dedicated workflow file and
`rows679-681/hosted/control/**` on the active E1052 problem branch. Receipt
paths are excluded. Its final step requires both exact row gates and
durable publication to have passed. All output scopes keep whole-H3,
stock-checker, upstream publication and merge verdicts unset.

## Review and launch

All generation pins in this packet are concrete and independently accepted.
Root publishes the reviewed controls and workflow in one commit. The earlier
draft refused execution while its generator pins awaited review.
Publication of an enabled control request triggers the one intended run.
Later evidence and acceptance artifacts belong outside `hosted/control`.
