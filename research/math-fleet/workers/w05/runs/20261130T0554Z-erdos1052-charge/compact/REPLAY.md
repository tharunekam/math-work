# Replaying the finite certificate for the Erdős 1052 branch starting at 43

The certificate starts at depth 46 with \(b=43\), \(c=0\), \(D=8388608\), and \(X=\{5,13,17,31,43\}\). The target and its exact merged parent are recorded in `../CANDIDATE-ELIGIBILITY.json` and `../CANDIDATE-PARENT.lean`.

Run this command from the directory containing `final_replay.py`. Python 3 uses only its standard library. The two Lean includes contain all data required for the calculation.

```sh
python -I -S final_replay.py --data compact/ChargeWitnessData.lean.inc --divisors review/CompactCompositeDivisors.lean.inc --report-dir compact
```
`FINAL-NATIVE-REPLAY.json` records the 20,960 charge rows in depth-first order. Each missing successor that lacks a direct inequality receives a checked proper divisor. The run reads all 978,910 bits of the charge tape. `EXECUTABLE-REPLAY.json` independently compares the order of the recursive child list at every row against the execution order in `ChargeTraversal.lean.inc`. `STANDALONE-REPLAY.json` records the same command's execution with the three input files in an otherwise empty temporary directory.

The tape uses 240-bit little-endian natural-number limbs. A row starts with an 11-bit cut code and a 5-bit precision \(r\), followed by one \(r\)-bit charge amount for each factor in ascending order. Cut code 0 denotes \(b+1\), code 1 denotes the charge horizon \(H\), and code \(2+i\) selects element \(i\) of the cut table. Every state reconstructs its horizon from its own factors and remaining rational budget. The evaluator checks each rational charge by integer cross-multiplication and tests each claimed composite divisor against the original integer.

Lean kernel acceptance is tracked separately by the exact-target checker.
