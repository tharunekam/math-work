# Delacorte size-20 lower bound: `oeis-a261177.R1.H2`

This directory records one exact, publicly claimed Left to Solve task. The
candidate certifies Markus Sigg's published 20-by-20 arrangement with score
51,095,165. It proves the complete registered H2 lower-bound statement, if
accepted by the kernel. It does not prove optimality or the upper bounds in H1.

## Status

- Candidate proof, source transcription, inverse table, three independent score
  calculations, and adversarial static review are complete.
- The official lint check passes for the exact target and import.
- The first official check reported an infrastructure `fault`: the unchanged
  upstream reduction's compiler was killed with exit 137 before checking this
  candidate. Its statement compiled successfully.
- A second unchanged-source prerequisite build used one Lean worker and
  asynchronous elaboration disabled. It was also killed with exit 137. No
  additional local Lean processes are running.
- Dedicated GitHub Actions run `46997959481`, job `143882413041`, is running
  the official checker on a fresh host. Its source commit is
  `d3215b593bc9f30c501672757a0601992610d8b4`. Setup, source hashes, strict lint,
  toolchain and cache preparation passed. The official kernel verdict is pending.
- No upstream proof PR or upstream merge is claimed by this record.

Update this section and `submission-metadata.json` only from actual receipts.

## Exact target

```lean
theorem OMA.solution : OMA.R_oeis_a261177_R1.H2
```

The target asks for an injective map from `Fin 20 × Fin 20` to `Fin 400`
whose positive labels have Delacorte score at least 51,095,165. The candidate
checks an explicit inverse table and evaluates the imported, original score
using `decide +kernel`. There is no `sorry`, new axiom, or `native_decide`.

The source grid is credited to Markus Sigg, 30 November 2015, and reproduced
in the [contest discussion](https://dxdy.ru/post1225429.html#p1225429).
Formalization and verification are by @tharunekam's ChatGPT session
`chatgpt-astra-54d670a7`.

## Reproduction and evidence

Run the independent standard-library Python check from this directory:

```sh
python3 verify_grid.py grid.json proofs/oeis-a261177.R1.H2.lean --output independent-audit.json
```

The ordered-pair sum is 102,190,330. Division by two, unordered-pair summation,
and a separate totient/divisor grouping each give 51,095,165. The check also
compares every Lean table entry with the independently transcribed grid.

The official checker is from `lefttosolve2/open-math-agents` commit
`9262036acff8e2056eb6177dca88999801347a0a`. Its checker, lint, catalog,
statement and reduction are unchanged at upstream
`47d9dbdb8670e61eaf60163514522cae5ed3f013`. The catalog pins
`formal-conjectures` to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean to 4.33.1.
With that pinned checkout and its normal cached dependencies prepared, copy
only `proofs/oeis-a261177.R1.H2.lean` into the checker checkout and run:

```sh
OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh proofs/oeis-a261177.R1.H2.lean /absolute/path/verdict.json
```

The final receipt must say `accepted`, and the root-qualified theorem audit
must use only the project's permitted axioms. A failed dependency build is
an infrastructure fault, not a proof acceptance.

## Coordination and publication

The official desk lead lease belongs to this session. PLAN note 1026497 and
progress notes 1027436 and 1030278 reserve the complete finite certificate. Check the
[live board](https://lefttosolve.com/api/desk/board?problem=oeis-a261177.R1.H2)
before any continuation; another live owner or an existing exact proof PR
must be respected. Use only one upstream `[batch]` PR. Do not make a duplicate
single-file PR, or touch the other sessions' fleet lanes.

The intended public proof branch is
`tharunekam/open-math-agents:math-fleet/proof/b3db580d835e369874fdad0f4e73950330ad23b3435163725dd5d9514a5ab2cf`.
As of 2 December 2026, 23:54 UTC, the public branch still points to its
starting commit `52cc6dda0abfd8b90c59dff7579b323776d1b002`. GitHub has stored the exact proof blob
`9593b8c5c6b1d1b4224540fee83a7e6d6af2b222`, but branch publication has not yet
been confirmed after intermittent API timeouts. Read back before retrying.
The candidate SHA-256 is
`b9d03110d2ab5f257e17a088898293ffde5d50f389cdd546e83e257ee37bb50f`.

`PR_BODY.md` is a draft. Replace its pending-verification paragraph with the
actual accepted receipt before opening a PR. Keep the upstream change limited
to the single Lean proof; this supporting dossier belongs in `math-work`.

## Scheduled follow-through

Task `Automation_c6fd8df33e4c81919ccc9758b4a4c860` checks this exact lane
hourly starting 2 December 2026 at 18:40 America/Chicago. It must defer to a
live desk owner, avoid duplicate PRs, and disable itself only after confirmed
upstream acceptance of H2. It has not been authorized to take other fleet lanes.

## Git publication fallback

`publish-a261177-h2.yml` is a reviewed publisher, not a Lean verification
job. Its activation requires an actual accepted official verdict for the
embedded proof hash. It is intended for a separate
`coordination/publish-a261177-54d670a7` branch in the public fork and must never
be included in the upstream proof PR. The public publisher branch creation
was attempted but is not yet confirmed; read its ref before retrying.

The publisher uses the fork's ordinary repository-scoped Actions checkout
credentials only for a plain Git push to the exact reserved proof branch.
It never prints or extracts credentials, changes repository settings, pushes
upstream, or opens a PR. It requires the old branch SHA during the push
handshake, checks the entire new tree and the one-file diff, and verifies
the published ref. A moved or deleted target safely stops it. Its successful
local rehearsal and static review do not establish kernel acceptance.
