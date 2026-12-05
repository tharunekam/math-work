# Variable-guided replay for Erdős 107 H4

The 522,470-byte Candidate.lean targets the canonical case
`OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H4`.
Its formal signature passed the stock linter. This alternative has no pinned Lean kernel verdict and is research material, with no submission or credit.

## Proof data

The original fixed geometry has 1,040 Boolean variables and 35,751 clauses.
The seed-23 certificate archived under this worker was reduced by backward
checking. The resulting LRAT has SHA-256
`209e15d1ffdf3f08283a5bfb24c235f0ba3e37e987b660f9dbbf9145491505`.
Keeping only literals used to derive each conflict and pruning redundant
consequences gives a 10,003-row learned proof whose LRAT has SHA-256
`ae49726593641b61846a3310641671f85a6f67970af45eb8229224fc8d5243f2`.
Its 7,039 geometric clauses correspond to original rows. The last learned
clause is empty.

The Lean file encodes the physical-variable map, original and learned rows,
and 42 advice bits per learned row. Forty bits filter variable classes. The
remaining two choose among four unit-clause priorities. Independent replay
decoded the actual Lean tables and checked all 1,024,696 resulting antecedents
against the full geometric CNF. The longest chain has 348 antecedents.

## Reproduce the independent check

From the worker directory, use Python 3 on Linux and the C `lrat-check`
executable built from marijnheule/drat-trim at commit
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`:

```sh
python3 alternatives/variable-guide/replay.py /path/to/lrat-check /tmp/w129-variable-replay --jobs 4
```

The script reads Candidate.lean, the worker's cert/geometric_cnf.py and
lean/propagation.py. It reconstructs each input clause in the original
geometry, regenerates every LRAT antecedent and streams the full certificate
into the C checker. A successful invocation checks the expected source,
geometry and reconstructed LRAT digests and writes receipt.json. The exact
stock linter verdict and the two independent replay receipts are included here.
