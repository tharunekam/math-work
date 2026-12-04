# Direct RUP review of retained C3333 clauses

## Result

All **2049** distinct retained strengthening clauses were tested against the
same unstrengthened base. **1029 passed direct RUP**; **1020 were not established
by unit propagation**. A result in the latter class does not invalidate a clause
or establish that its negation is satisfiable. In particular, all eight retained
unit clauses remain in that class, so their separate derivations are still
needed.

| Retained clause family | Direct RUP pass | Not established by UP |
| --- | ---: | ---: |
| component-cut | 278 | 148 |
| exact-quadrant-core | 80 | 18 |
| independently-strengthened-saved-core | 9 | 337 |
| lifted-strengthened-saved-core | 5 | 202 |
| live-resolution-lifting | 66 | 2 |
| prior-component-cut | 561 | 306 |
| saved-resolution-lifting | 30 | 7 |
| **Total** | **1029** | **1020** |

Stage 2 contributes 764 passes and 420 unestablished clauses. Stage 3 contributes
265 passes and 600 unestablished clauses. Every pass is tested directly against
the base: passing clauses were not added for later queries.

## Exact inputs

The full frozen source is
`/workspace/scratch/53e3f53c6189/c3333-replay/complete-c3333.cnf`, with 18642 variables,
352737 clauses, and SHA256
`83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a`.

`base.cnf` contains its first 296256 clause lines, with only the DIMACS header
count changed. These are the 75228 master/interface clauses followed by four
55257-clause renamed quadrant blocks. All later strengthening clauses, appended
units, and the extra transpose-normalization clause are excluded. The resulting
4768254-byte file has SHA256
`b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906`.
The copied file is mode 0444 and the in-memory clauses are a tuple of tuples.

The candidate source is
`/workspace/scratch/53e3f53c6189/c3333-bridge-review/core-provenance/retained-cuts.jsonl`.
Its byte-identical local copy has SHA256
`217c2e1017747b4fa0f9483d0fe7004456a681e4461c1ea8556f4522c7259bc5`.
All 2049 candidates are distinct, nonempty, non-tautological clauses. Every
listed original candidate clause ID was matched against the full source after
literal normalization. No source input was edited. Full-source, candidate-source,
and base SHA256 values were compared before and after the review and stayed equal.

## Method and controls

`propagation_review.py` loads the base into a fresh PySAT `Minisat22` instance.
For each clause C it calls only
`propagate(assumptions=[-lit for lit in C], phase_saving=0)`.
A reported conflict yields `DIRECT_RUP_PASS`; otherwise the result is
`NOT_ESTABLISHED_BY_UP`. The script never calls a solve/search API and never adds
a tested or derived clause. It records no large propagation trails.

The solver reports 18642 variables and 295725 internal clauses both before and
after the queries. That internal count is distinct from the serialized 296256
input clauses. Decisions, search conflicts, and restarts remain zero. The only
changing search statistic is propagation count, from 2899 at bootstrap to
2710141 after all tests. Empty-assumption propagation reports no conflict both
before and after the candidate tests. A per-query propagation conflict does not
increment the solver's search-conflict counter.

Four controls use the formula `(1 or 2) and (not 1)`: the entailed clause `[2]`
passes; the false candidate `[-2]` fails even immediately after that conflict;
the positive test passes again; and an empty-assumption test remains consistent.
The negative control has the explicit satisfying assignment `1=false, 2=true`,
which falsifies its candidate. All four controls passed. Their exact calls and
outputs are in `controls.json`.

This uses Python 3.12.16 and python-sat 1.9.dev24. The native solver library has
SHA256 `a74dd4a5b1b3959f181514130a12282324841f3a1e934092d4ac3437cc68cd91`.
The complete run took 0.980 seconds and used at most 82300 KiB RSS, within a
120-second wall cap, 1536 MiB address-space cap, 16 MiB per-file cap, and a
512 MiB initial disk reserve. No network operation was performed.

## Scope and files

The passing set identifies clauses whose additional derivation can potentially
be replaced with a direct RUP witness from this base. This packet records
propagation API evidence; it does not itself include RUP hint certificates,
Lean kernel checking, or official acceptance. The physical encoding and
catalogue semantics of the base remain separate obligations.

- `summary.json`: exact hashes, versions, bounds, statistics, and family counts.
- `results.jsonl`: all clauses with original provenance, assumptions, and results.
- `direct-rup-clauses.json`: the 1029 passing rows.
- `not-established-by-up.json`: the 1020 remaining rows.
- `controls.json`: positive, negative, and state-reset controls.
- `propagation_review.py`: the complete local review code.
- `base.cnf` and `retained-cuts.jsonl`: frozen inputs.
- `run.stdout.log` and `run.stderr.log`: captured invocation output.
- `file-manifest.json`: SHA256 and size of every other packet file.

Invocation, from `/workspace/scratch/53e3f53c6189`:

```sh
python3 -B c3333-direct-rup-review/propagation_review.py > c3333-direct-rup-review/run.stdout.log 2> c3333-direct-rup-review/run.stderr.log
```

The script intentionally refuses to overwrite a finished `summary.json`.
Reproduction should use a separate output directory after changing its `OUT`
constant; preserve this receipt.
