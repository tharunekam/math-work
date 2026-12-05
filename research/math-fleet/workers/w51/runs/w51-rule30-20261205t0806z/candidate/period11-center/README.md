# Periodic center words with three black residues

For every period equal to eleven or at least thirteen, every rotation of the periodic word whose black residues are 0, 2, and 3 is excluded from the actual Rule 30 singleton center at every possible onset. The result for periods at least thirteen follows from a stronger phase-schedule theorem. The four-tick burst `1011` may be separated by any periodic sequence of white gaps of length at least nine.

The proof uses the local rule and the singleton initial condition. Two adjacent columns cannot become jointly periodic because the inverse update propagates the repetition to the expanding western edge. Six eastern cells suffice to certify the western neighbor once the center word is prescribed. For the period-eleven word, the integer rank decreases or the adjacent western bit follows the current phase of one of two words, with masks 1003 and 907. The rank must eventually stabilize. The same argument with a thirteenth, optional waiting phase covers variable gaps.

The discrete certificate tests every outgoing transition, including both possible values of the unobserved seventh eastern cell. The Python reconstruction computes the tables from strongly connected components. Lean checks the transition inequalities directly and then proves the spacetime implication for every time.

The one-period certificate has 704 states, 1,408 tested boundary choices, 1,056 distinct transitions, and maximum rank 28. Its two recurrent components contain 138 and 16 states. The variable-gap certificate has 832 states, 1,344 distinct transitions, and maximum rank 42.

The verified statements include `W51.Word13.excludes_rotation`, `W51.BurstGate.no_schedule`, and `W51.BurstGate.excludes_rotated_long`. Each uses only the standard Lean axioms reported in the saved checker receipts. The general center-column nonperiodicity conjecture remains open.

## Numerical reproduction

Run from this directory with Python 3.

```sh
python check_word13.py
python check_schedules.py --verify-lean W51BurstGate.lean
```

The two JSON outputs can be compared with `period11-graph.json` and `held-burst.json`. The wider finite search can also be reproduced from its nine burst words.

```sh
python check_schedules.py --width 8 --gap 10 --words 1 11 1011 1101 101 1111 10111 11011 10011 --tables > mixed-tables.json
python build_mixed.py --input mixed-tables.json --output mixed
```

A prior treatment of the relationship between adjacent periodic columns and the effective right-side gate appears in Morpholib's October 20, 2026 submission, particularly Theorem 21. Its documented long-black-run families and the fixed words here use different run-length conditions. [Pinned submission](https://github.com/fractastical/morpholib/blob/d699b9617a29e3f0107c2b3f52c1398ccbabbf48/docs/RULE30_PRIZE_SUBMISSION.md)
