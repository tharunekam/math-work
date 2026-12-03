# Affine and red-pattern strengthenings for Green14 H4

The original formula has 21,602 clauses. Two independent strengthenings give further clauses certified by unit propagation from that formula. Neither 60-second CaDiCaL run reached the empty clause.

## Red-pattern obstruction

If the six cells (u+hR) are red, with positive (h) and (R=\{0,3,5,12,14,17\}), then every cell (u+h(-17+3j)), (0\le j<17), is blue. Here all referenced cells must lie in the 278-cell prefix. For each target cell, two red cells complete a red 3-AP if that target is also red. The 17 blue cells would form a prohibited blue AP. The ordered pairs of red offsets for the increasing targets are

```
(0,17) (0,14) (3,17) (3,14) (0,5) (5,12)
(3,5)  (3,5)  (0,14) (0,5)  (12,14) (12,14)
(5,12) (12,17) (3,14) (0,14) (3,17)
```

Each pair can be checked directly by sorting its two entries together with the target offset and comparing the gaps. The same implication applies under reflection.

The enumeration in `negative_motifs.cpp` searches 3-AP-free red sets containing 0 with maximum at most 32, stopping each branch on its first forced 17-AP. For the six- and seven-cell templates, `motif_cnf.py` explicitly emits all 17 red-AP reason clauses and the final blue-AP reason, looks them up by exact original signed literals, and verifies every unit propagation. This produces 715 distinct width-six clauses and 130,340 width-seven clauses after removing width-seven supersets of a certified width-six clause. The 141 arithmetic templates, including their witness pairs, occupy 31,931 bytes. The complete generated DIMACS for the width-seven trial occupies about 4.9 MiB. Only the templates would need representation in a future proof using this family.

## Learned-clause transport

For each learned clause in the prior incomplete ASCII LRAT, `affine_audit.py` measures the transitive support of its original reasons. `build_affine.py` maps integer coordinates by translation, dilation, and (in the guarded variant) reflection. Referencing the fixed right red cell or the two fixed blue cells introduces explicit conditional literals. The lowest-width proposals are independently tested by `ucp.cpp` against the original formula. `validate_probes.py` independently replays every individual RUP hint and filters any duplicate of an original clause before writing solver input. This last step ensures the retained strengthens need no global symmetry or translated boundary assumption.

| Strengthening | New clauses | Original-only RUP verification |
| --- | ---: | --- |
| Positive affine maps of guard-free source additions, final width at most 16 | 410 | 11,954 hints |
| Guarded affine maps including reflections, final width at most 15 | 2,898 | 276,203 hints over 2,899 verified proposals, one original duplicate |
| Six- and seven-red motifs | 131,055 | 18 reason clauses per generated clause |

## Bounded full-formula tests

All inputs use the same Boolean meaning and the original clause ordering, with new clauses appended. CaDiCaL 2.1.2 ran one minute on each full input.

| Input | Clauses | Conflicts | Propagations | Result |
| --- | ---: | ---: | ---: | --- |
| Original, prior comparison | 21,602 | 1,596,109 | 61,250,764 | UNKNOWN |
| Guarded affine additions | 24,500 | 1,742,280 | 66,137,449 | UNKNOWN |
| Red-pattern additions | 152,657 | 933,855 | 34,490,800 | UNKNOWN |

Conflict counts measure work performed and do not estimate progress toward UNSAT. No certificate was produced on these timed runs. No Lean source, ownership record, or external system was changed. The frozen bridge and the independent kernel audit are under `../formal/`.

Ahmed's original exhaustive upper-bound computation used an optimized DPLL procedure and reported 301 aggregate CPU-days for the unrestricted 279-cell instance. Its published 278-cell example certifies the lower bound. The later Ahmed–Kullmann–Snevily paper reports that example is unique, based on complete enumeration. Neither of these papers supplies a compact replayable H4 proof. The primary sources are [Ahmed 2010](https://math.colgate.edu/~integers/k32/k32.pdf) and [Ahmed–Kullmann–Snevily 2014](https://arxiv.org/abs/1102.5433).
