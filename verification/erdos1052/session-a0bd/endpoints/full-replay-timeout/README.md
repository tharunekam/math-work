# Original endpoint full replay: authenticated kernel timeout

Session: `sess-20261211-2244-a0bd`. Source commit: `c53b13c5ec962c95b566b3cf26dac09b2c7ce75a`.

[Run 48908295749](https://github.com/tharunekam/math-work/actions/runs/48908295749) and job `150416818979` completed with **failure** at 2026-12-12 01:16:24 UTC. This packet preserves that failure; it is not a proof acceptance or ownership release.

## Authenticated result

All **32 recorded commands** exited zero: the actual Formal Conjectures build, all 30 module compiles, and the fresh eight-type/eight-axiom audit. All 18 strict modules were quiet. The 12 unchanged inherited modules retained their original warning policies; 225 warnings came from eight canonical ancestor modules and are preserved exactly. Every named axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.

The **attempted 33rd command**, the fresh `UnitaryEndpointExclusions` kernel replay, timed out after 600 seconds. The original driver raised before recording that command or its partial streams. No kernel exit-zero receipt exists. The planned 34th command, the separate fresh `UnitaryNextSeedBounds` replay, was not reached. Job cleanup explicitly terminated an orphan `leanchecker` process. Both endpoint application scopes remain claimed and awaiting their complete gate.

The original artifact is [16587469272](https://github.com/tharunekam/math-work/actions/runs/48908295749/artifacts/16587469272): 70,270,601 bytes, SHA-256 `277889ce8593e49ce3496e9c5aa49debd01b0e4716bb1634d9d59781ef4f3bc3`. The independent authenticator read all 104 ZIP members, compared all 30 source bodies to frozen Git identities, and streamed and hashed all 62 actual native object bodies. The compressed native archive is 71,439,740 bytes with SHA-256 `d832cf9c9e002b388211b707352ae94ec09fced3f8eae570015e5a2030cc7ec0`. The 103 small ZIP members are retained under `artifact/`; the large native archive stays in the original downloadable ZIP rather than being duplicated in Git.

The exact controls from the failed source commit are frozen in `frozen-controls/`. Raw run/job/artifact metadata, the full job log, ZIP/native/source/command manifests, explicit types and axiom outputs, and `review.json` make the result reviewable. `authenticate-timeout.py` reproduces the authentication from the original ZIP and local Git objects. Actual native byte authentication is not an independent kernel success.

## Reviewed bounded retry

`proposed-retry/retry.diff` is the reviewed activation diff. Only fresh kernel calls receive 1,800 seconds; all other checker calls retain 600 seconds. The workflow allowance becomes 90 minutes. All 34 required command arguments, 30 Lean sources, 18 strict warning policies, 12 inherited policies, eight exact type checks, eight standard-only axiom reports, and both separate `--fresh` kernel replays are retained.

Command output now streams to files from launch. Each command runs in an exclusive POSIX process group. A timeout kills that group, records the actual termination code and timeout flag, hashes and preserves partial output, appends the failed command record, and rethrows `TimeoutExpired`. A racing zero return code cannot turn a timeout into success. Only completion of both fresh kernel replays may set the success flag.

The 32 completed commands took 965.992 seconds, plus roughly 100 seconds of setup. Two bounded 1,800-second kernel replays fit within the 90-minute job budget with approximately 12 minutes of margin. This is a measured retry allowance, not a prediction of acceptance. The proof sources, request, inventory, type-audit source, and acceptance authenticator remain byte-identical.

The old local ZIP cache was removed only after confirming its original digest and a matching unexpired GitHub artifact. `cache-removal.json` and `prior-cache-artifacts.json` preserve that authorization check. No other cache or peer file was removed. The original failed run and all earlier failed/development records remain preserved.
