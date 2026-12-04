# Connecting the northwest hole catalog to a legal packing

The full Pattern helper uses this premise: the three uncovered cells in the northwest 17-by-17 corner of a legal packing of the 35-by-35 board form one of 658 listed patterns. The intended Lean statement is:

```lean
theorem nw_pattern_of_three_holes (F : Family) (hF : IsPacking 35 F)
    (h3 : (nwHoles F).card = 3) :
    ∃ i : PatternIndex, nwHoles F = pattern i
```

Here is the external certificate argument, including the model that a counterexample would give. The CNF is a *standalone catalog problem*. Its variable numbers are local to this input and must not be copied directly into the full-board CNF.

1. For each of the 1,152 legal tile placements meeting the northwest corner, set its bit iff the full five-cell tile belongs to the packing. Set each of the 289 hole bits iff that cell is uncovered. Every northwest cell has either exactly one chosen tile covering it or a hole, and physically intersecting chosen tiles cannot coexist, including when their intersection lies outside the corner. The incidence replay matches all 53,840 covering and exclusion rows byte-for-byte. In particular, 1,044 distinct tile pairs overlap only outside the northwest corner; checking only clipped tile footprints would miss these conflicts.
2. Give the 867 counter flags their inclusive prefix-threshold values. With exactly three true hole bits, these flags satisfy rows 53,841–55,857. The cap-3 replay checks soundness with arbitrary auxiliary bits and checks this explicit construction for completeness.
3. Suppose the hole set does not match any of the 658 three-cell Lean patterns. Each corresponding three-negative-literal blocker then has a true literal: a three-element set cannot contain a different three-element set. Each of the other four rows blocks an *exactly two*-hole set, using a positive literal for every cell outside that set. Our three-hole assignment satisfies all four. These are the last 662 clauses, rows 55,858–56,519.
4. All clauses would therefore be satisfied. The retained positive-hint LRAT refutes these exact clauses under their original numbers. The replay below checks 19,836 additions using 1,183,030 positive hints and obtains the empty clause at ID 95,902. Thus no such counterexample assignment exists.

The scripts and their results supply externally replayable evidence for this particular northwest-catalog implication. None evaluates an arbitrary Lean term of type `IsPacking` or imports the refutation into the Lean kernel. To discharge the Lean premise, formalize the assignment above, relate its rows to the parsed input by checked equalities, and import a kernel-checked refutation of the original numbered CNF. The smaller reindexed `input-core.cnf` cannot be substituted into this trace. The resulting catalog lemma would discharge one premise of `physical_normalization_clause`; proving the complete saved C3333 CNF and handling the other budget orbits are separate tasks.

## Reproduction

The original [certificate archive on the worker branch](https://github.com/tharunekam/math-work/blob/a965ee1ac49aedfb53bac1c8cfe30328cd0778f1/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/certificates/c3333-catalog-review.tar.gz) has SHA-256 `aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612`. For the replay workspace, save it as `c3333-catalog-review/certificate-bundle.tar.gz`; the blockers also read the archive's `source/projections-17.json` at `c3333-catalog-review/source/projections-17.json`. Use the exact [frozen Pattern sources](https://github.com/tharunekam/math-work/tree/4be39f300d5033d142949f2a61138cf6f0635900/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v12) and the sibling evidence directories named below. The two pinned q0 map files are included as c3333-concrete-encoding-review/{tile-map,hole-map}.csv beside this handoff.

```sh
python3 -B c3333-corner-incidence-bridge-v1/verify.py | cmp - c3333-corner-incidence-bridge-v1/VERIFIED.json
python3 -B c3333-corner-cap3-bridge-v1/verify.py | cmp - c3333-corner-cap3-bridge-v1/VERIFIED.json
python3 -B c3333-corner-blocker-bridge-v1/replay.py | cmp - c3333-corner-blocker-bridge-v1/RESULT.json
python3 -B c3333-corner-catalog-bridge-v1/check_positive_lrat.py | cmp - c3333-corner-catalog-bridge-v1/REFUTATION.json
```
