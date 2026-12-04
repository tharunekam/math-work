# Ordered direct-RUP witnesses for retained C3333 clauses

## Result and scope

This packet exports **1,029 concrete ordered RUP witnesses**, each proved against
the **same fixed base of 296,256 clauses**. The independent replay consumes 60,428
positive base-clause IDs: 59,399 unit-propagation steps followed by 1,029 conflicts.
No witness refers to a previously added candidate. The median witness has 22
hints; the smallest has 10 and the largest 1,416. The union of referenced base
clauses contains 17,347 distinct IDs.

All 2,049 frozen candidates were tested by the new deterministic propagator. Its
classification agrees exactly with the preceding `c3333-direct-rup-review`
packet: 1,029 direct-RUP passes and 1,020 clauses not established by unit
propagation. **All eight retained unit clauses remain unestablished**:
`[-446]`, `[-4]`, `[-311]`, `[-753]`, `[-184]`, `[-573]`, `[-11]`, and `[-746]`.
An unestablished result is not a counterexample or an invalidity verdict.

| Family | Witnesses | Not established by UP |
| --- | ---: | ---: |
| component-cut | 278 | 148 |
| exact-quadrant-core | 80 | 18 |
| independently-strengthened-saved-core | 9 | 337 |
| lifted-strengthened-saved-core | 5 | 202 |
| live-resolution-lifting | 66 | 2 |
| prior-component-cut | 561 | 306 |
| saved-resolution-lifting | 30 | 7 |
| **Total** | **1,029** | **1,020** |

Stage 2 has 764 witnesses and 420 unestablished clauses. Stage 3 has 265 witnesses
and 600 unestablished clauses.

This is a computational certificate packet for these clauses. It is **not an
UNSAT refutation, Lean kernel verification, a complete C3333 encoding bridge, a
semantic proof of the physical problem, or official acceptance**. The remaining
cuts and units still need derivations; the meaning of the fixed base remains a
separate obligation. No solving, branching, learned clauses, network operation,
shared-worker operation, or lease mutation was used here.

## Fixed input and clause numbering

The included read-only `base.cnf` is byte-identical to the frozen base:

```text
variables: 18642
clauses:   296256
bytes:     4768254
SHA256:    b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906
```

Its body is exactly the first 296,256 clause lines of
`c3333-replay/complete-c3333.cnf`; only the header count differs. The full source
has SHA256
`83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a`.
The base consists of the 75,228 master/interface clauses and four renamed
quadrant blocks of 55,257 clauses each. Later strengthening clauses, appended
units, and transpose normalization are excluded.

The candidate provenance is
`c3333-bridge-review/core-provenance/retained-cuts.jsonl`, SHA256
`217c2e1017747b4fa0f9483d0fe7004456a681e4461c1ea8556f4522c7259bc5`.
The frozen classification is `c3333-direct-rup-review/results.jsonl`, SHA256
`d7d6a7aab4c9a30fa10963afabb15cf90c90756f12038c4eae21d652171bd7eb`.
Packaging rechecked the exact source prefix, all 2,049 provenance records, and
all 2,057 listed original candidate clause IDs. Source hashes matched before and
after the work. Exact paths, hashes, sizes, and ancestry checks are in
`sources.json`.

**Hint IDs are one-based serialized base-clause IDs, in the range 1–296256.**
The LRAT additions receive new IDs 296257–297285 in witness order. These new
proof IDs are distinct from each row's `original_cut_candidate_id` and
`all_original_candidate_ids`, which refer to the strengthened source.

The serialized base contains 384 repeated literal occurrences. The extractor
and replay checker discard repetitions in memory because a disjunction is
unchanged by a repeated literal. They retain all clause IDs and input bytes.
The pinned drat-trim parser independently reports duplicate-literal removals;
its warnings are retained in the raw logs.

## Certificate format and independent replay

`witnesses.jsonl` contains one provenance-preserving record per passing candidate.
The important fields are:

| Field | Meaning |
| --- | --- |
| `clause` | The retained candidate being proved |
| `assumptions` | Its literal-wise negation |
| `ordered_positive_hints` | An ordered sequence of base-clause IDs |
| `final_conflict_clause_id` | The last hint, falsified after the preceding steps |
| `candidate_index` | One-based position among the 2,049 frozen candidates |
| `witness_index` | One-based position among the 1,029 passing candidates |
| `proof_clause_id` | The addition's new LRAT ID |

`direct-rup.lrat` encodes those same records in the positive-hint LRAT addition
format:

```text
new_clause_id candidate_literals 0 positive_base_hint_ids 0
```

Every candidate is nonempty. There are no deletions, negative/RAT hints, or empty
clause additions. `direct-rup.drup` contains the same 1,029 candidate clauses as
a plain partial DRUP proof for the external checker.

The C++ extractor uses deterministic occurrence-count propagation. Each query
starts fresh, assigns all negated candidate literals, seeds original unit
clauses in increasing ID order, and processes the assignment queue and literal
occurrences in their fixed input order. It records the base reason for each
forced literal. After a conflict, it follows only the conflict's dependencies
backward, orders the selected reasons by assignment order, and appends the
conflict clause. It adds no tested or derived clauses to the formula.

The Python replay checker is a separate implementation. It does not import the
extractor and has no SAT-solver library, propagation queue, watcher, occurrence
index, or search. For each witness it starts again with only the negated
candidate assumptions. It reads the named base clauses directly, requires each
nonfinal hint to have exactly one unassigned literal and no true literal, assigns
that literal, and requires the final hint to be completely false. Hints outside
the original base, satisfied clauses, nonunit hints, a missing final conflict,
and trailing hints after a conflict are rejected. It also compares every LRAT
and DRUP line with its JSON record.

All 1,029 witnesses replayed successfully. Twelve controls passed, including
positive examples, a false conclusion, a nonunit first hint, zero/negative IDs,
a reference to an added clause, truncated witnesses, and a trailing hint. The
complete per-witness results and controls are in `replay-receipt.json`.

### A ten-hint example

Witness 15 proves the original clause 296376:

```text
-576 -440 -309 3382 0
```

Assume `576`, `440`, `309`, and `-3382`. The hints give:

| Base clause ID | Base clause | Result |
| ---: | --- | --- |
| 17304 | `-310 -576` | `-310` |
| 17315 | `-312 -576` | `-312` |
| 17319 | `-442 -576` | `-442` |
| 17322 | `-444 -576` | `-444` |
| 10535 | `-440 -441` | `-441` |
| 181441 | `-440 -14003` | `-14003` |
| 181442 | `-440 -14004` | `-14004` |
| 178197 | `-309 -14002` | `-14002` |
| 185742 | `-14293 3382` | `-14293` |
| 181472 | `310 312 441 442 444 14002 14003 14004 14293` | Conflict |

Every literal in the last row is false. The full annotated record is
`worked-witness.json`. This illustrates the concrete proof data available to a
future Lean importer. Such an importer must formalize clause lookup, repeated
literal semantics, fresh assumptions, sound unit steps, and the final conflict;
this packet itself contains no Lean theorem claiming those checks.

## Actual pinned drat-trim validation

The unmodified binary used was
`c3333-verifier/drat-trim/drat-trim`, SHA256
`b6974d090765ed6191d94fede7a082e58b5020c655865a27a2ad98214f6a3f74`.
Its source `drat-trim.c` has SHA256
`d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`.
Both hashes matched before and after checking. The options were
`-f -U -I -t 120`: forward checking, RUP additions only, ASCII input, and a
120-second internal time limit. A separate subprocess wall cap was also 120
seconds per invocation.

For the genuine 1,029-line proof, the actual process returned **exit code 1** and
printed:

```text
c VERIFIED derivation: all lemmas preserve satisfiability
c WARNING: no empty clause detected, this is not a refutation
s DERIVATION
```

This binary reserves exit 0 for an UNSAT result. Exit 1 alone cannot distinguish
an accepted partial derivation from rejection; the exact markers above matter.

`negative-tail.drup` has those same 1,029 lines followed by the fresh-variable
unit `18643 0`. That check returned **exit code 1**, reached the last line, and
printed:

```text
c RUP check failed
c failed at proof line 1030 (modulo deletion errors)
s NOT VERIFIED
```

Thus the checker reached and rejected the deliberately non-RUP tail. No empty
clause was fabricated to force a refutation result. The forward DRUP check may
use earlier accepted additions; the independent hint replay is the evidence
that each exported candidate follows directly from the fixed base alone.

Raw stdout and stderr are preserved byte-for-byte in `drat-positive.*.log` and
`drat-negative-tail.*.log`; `drat-validation-receipt.json` records full commands,
exit codes, timings, hashes, and meaningful output lines. The full positive log
also contains the checker's internal core statistics; the physical proof file
contains exactly 1,029 additions, as checked independently.

## Bounds and development receipts

The completed extraction took 1.420 seconds including compilation, within its
120-second wall cap. The extractor subprocess took 0.372 seconds; its own
progress timer reported 0.327 seconds through the last query. Compilation and
extraction children peaked at 93,592 KiB RSS. The independent Python replay
took 0.671 seconds and peaked at 78,936 KiB RSS. The external positive and
negative checks each took about 0.417 seconds.

Extraction had a 768 MiB address-space cap, 120/125-second soft/hard CPU caps,
a 32 MiB per-file cap, and a 512 MiB disk reserve. Each external check had a
1,536 MiB address-space cap and a 16 MiB per-file cap. The completed packet is
about 7.8 MB, including the 4.8 MB base copy. No bounded partial batch was needed.

An initial input guard stopped before propagation after 0.017 seconds because
the base contains repeated literals. Its logs and receipt remain as
`extraction-attempt-1.*`; the parser was then updated to use disjunction
semantics without changing input bytes. During replay-control development, a
two-clause hint reversal was initially expected to fail; it is a valid alternate
unit order. That test expectation was corrected, and a three-literal nonunit
first-hint control was added. The final receipt uses the corrected controls;
the extracted witnesses did not change during this correction.

## Files and reproduction

The main deliverables are `base.cnf`, `witnesses.jsonl`, `direct-rup.lrat`, and
`direct-rup.drup`. The README, `summary.json`, `sources.json`, extraction receipt,
replay receipt, external-checker receipt, and `file-manifest.json` document their
scope and provenance. The manifest contains sizes and SHA256 values for every
other packet file. `independent-classification.jsonl` covers all candidates;
`not-established-by-up.json` preserves provenance for the remaining 1,020.

To replay the included certificates without altering this packet, from the
workspace root:

```sh
python3 -B c3333-direct-rup-witnesses/replay_witnesses.py --packet c3333-direct-rup-witnesses --base c3333-direct-rup-witnesses/base.cnf
```

To reproduce extraction, packaging, replay, and the pinned checker in a fresh
directory while the frozen source packets remain available:

```sh
python3 -B c3333-direct-rup-witnesses/run_extraction.py --out c3333-direct-rup-witnesses-reproduction
python3 -B c3333-direct-rup-witnesses/package_witnesses.py --packet c3333-direct-rup-witnesses-reproduction
python3 -B c3333-direct-rup-witnesses/replay_witnesses.py --packet c3333-direct-rup-witnesses-reproduction --report c3333-direct-rup-witnesses-reproduction/replay-receipt.json
python3 -B c3333-direct-rup-witnesses/validate_drat.py --packet c3333-direct-rup-witnesses-reproduction
```

The scripts intentionally refuse to overwrite completed receipts. These
commands use the original source paths for provenance and the pinned checker;
independent witness replay needs only the included base and the three
certificate files, plus `replay_witnesses.py`.
