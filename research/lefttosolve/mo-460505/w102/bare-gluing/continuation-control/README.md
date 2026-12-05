# Resume an unfinished W102 lane after its fourth wave

A new request is appropriate after a successful fourth bounded job that published mathematical results and still reports an unfinished frontier. Runs currently queued or in progress continue through their existing workflow. This intake only starts a successor when one lane has no running worker or active external reservation.

Use an up-to-date checkout of `tharunekam/math-work` on `research/math-fleet/w102`, Python 3 and an authenticated GitHub CLI with read access to Actions and job logs. Run the following command with the actual lane, predecessor run and latest attempt.

```sh
control=research/lefttosolve/mo-460505/w102/bare-gluing/continuation-control
python3 "$control/resume.py" prepare --lane positive --predecessor-run "$run_id" --attempt "$attempt"
```

The command writes one JSON manifest and prints its path and commit subject. Commit that file alone on the exact branch head used during preparation, then push to W102. Keep the subject exactly as printed. Each request path is immutable and includes its lane, predecessor, attempt and 40-digit checkpoint parent. The admission job independently recomputes the required checkpoint, frontier, exclusive lane availability and fourth-wave receipt. A scientific change after preparation invalidates a stale request. Fast-forward and prepare against the new results. Ordinary updates elsewhere on W102 after the request has landed are permitted.

The census lane identifies the first unresolved sample in canonical sample order and the next missing 64-case interval, using one-based inclusive case endpoints. The constructive lane recovers the depth-first frontier from stored exclusions, geometry results and completed nodes. Its next unit is a specific prefix requiring conditional geometry, a 128-placement interval with zero-based half-open endpoints, or the assembly of an orbit whose intervals have all been saved. Each request reserves the whole remaining lane in its canonical order because the existing runner advances through siblings after finishing that first unit. Other work can continue on the other lane. Each admitted wave uses the original worker concurrency key. Waves two through four require a real newly published mathematical result and an unfinished frontier.

The last published commit must be identifiable in the completed fourth job log. That commit must have added a mathematical JSON receipt for this lane, those exact receipt blobs must remain present, and its commit must be an ancestor of the requested checkpoint. An active lane, an intervening scientific run, an unchanged scientific snapshot, an exhausted frontier, a second request for the same snapshot or an overlap with a declared live external reservation prevents admission. A failed earlier job can use GitHub's existing rerun operation at the same checkpoint.

An external worker can declare an active reservation under `reservations/<lane>/<owner>.json` in this control directory. Include `lane`, `status` set to `ACTIVE`, the exact owned mathematical prefix/range, and an ISO-8601 `expires_utc` with a UTC offset. The affected intake checks the expiry. Update its status to `RELEASED` when completing the associated scientific milestone. These scheduling records have no mathematical meaning.

A connector-only coordinator may submit the compact seven-field manifest. Set `schema` to 1. Include `lane`, `predecessor_run_id`, `predecessor_attempt`, `last_published_scientific_commit`, `checkpoint_commit` and `next_unreserved_unit` as calculated from the actual fourth-wave checkpoint. For positive geometry this final object contains `sample`, `first_host_case`, `prefix_sha256`, `depth` and `operation` set to `conditional_geometry`. For an orbit interval it also includes `orbit`, `signed_start_inclusive`, `signed_end_exclusive` and `signed_orbit_size`, with `operation` set to `next_orbit_interval`. Census intervals use `sample`, `orbit`, `first_case`, `last_case`, `signed_orbit_size` and `operation` set to `first_host_interval`. The producer command supplies all variants. Use `requests/<lane>/<predecessor_run_id>-<predecessor_attempt>-<checkpoint_commit>.json` under the control directory and the subject `[w102-checkpoint] <lane> <predecessor_run_id>/<predecessor_attempt>`. The hosted admission job validates the same evidence for compact manifests and full manifests.

Scientific search can run for another bounded four waves. A later request must name that newly completed scientific predecessor and its fresh receipt. The coordinator creates no periodic status commits.

## Resume the constructive sample-323 prefix

The focused branch fixes first host 3 and second host 1392. The complete third-orbit prefix through case 1177 is pinned at `b5d4bba6c0e30ff8d0e64307594ac2f4262e89a7`. Third-host case 1177 has an exhausted fourth orbit and is excluded. The full 1,964-candidate replay and both additional geometric certificates are available at `ef7dab170a476ed5ec02f0320cb946540b04cdc8`. Third case 135 was subsequently excluded by checking all 2,244 compulsory fourth placements and replaying the oversized triangle of its only canonical survivor. The full fourth-orbit evidence is present at `5b807890c3518d4c7ca3b6a7eeedb54871950c25`.

The first resumed interval covers third cases 1178–1241. Case 1178 was its only candidate to pass the initial screens and reached 972 independently reconstructed plane cosets. Its exact coordinates and all 64 outcomes are pinned at `5e36cf885c7d8d38dbf6079b5393b89c76adbc41`. Its complete 1,964-placement fourth orbit subsequently excluded it. The fully resolved contiguous range 1–1241 is pinned at `2f63e372857b6a421ff9abd78dd395143b0024de`. Later operations can start from saved signed ranges.

```sh
w=research/lefttosolve/mo-460505/w102
control="$w/bare-gluing/continuation-control"
front="$w/bare-gluing/deeper/positive-323/case-1392"
python3 "$control/focus-frontier.py" --checkpoint-directory "$front/third-slices" --reservation-directory "$control/reservations/positive"
```

The command identifies the next free inclusive range, any isolated deferred cases, checked third-host survivors and any currently reserved fourth-orbit range. Use the latest W102 head and reserve the exact emitted range before starting. A new worker can add a distinct signed range under `reservations/positive/<owner>.json` without disturbing an existing fourth-orbit worker. The first block after that resolved prefix was 1242–1305. Always use the current unreserved endpoints reported by the command.

```sh
python3 "$control/focus-slice.py" --canonical "$w/constructions" --geometry "$w/bare-gluing/deeper" --transcript "$front/third-orbit-through-1177.json" --first "$first" --last "$last" --output "$front/third-slices/$(printf 'cases-%05d-%05d.json' "$first" "$last")"
```

The focused solver verifies that its source inputs match the pinned hashes and compiles the canonical C++ checker. It refuses an interval overlapping earlier saved work. Case 135 has complete downstream exclusion evidence and does not require further work. Commit a new case receipt to W102 and release its reservation with the result. A positive fourth-host candidate still requires continuation and full ambient-model verification.
