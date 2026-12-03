# Computational checkpoint for Green14.W_3_17.R1.H1.R1.H4

The files test whether a 278-cell prefix obeying the exact H4 hypotheses could extend by a red cell at index 278. There is no completed refutation, satisfying assignment for the full negation, or Lean proof in this directory. The fully numerical results and file digests are in `manifest.json`.

## CNF correspondence

DIMACS variable `i + 1` denotes red at zero-based cell `i`. For an arithmetic progression starting at `a` with positive difference `d`, the red-avoidance clause has negative literals and the blue-avoidance clause has positive literals. The outer loop is over increasing `d`, the inner loop over increasing `a`, and the literals over increasing position within the progression. The generator independently compares each complete family with an alternative enumeration by first and last cells.

| Clause family | Number | Meaning |
|---|---:|---|
| Negative triples in the prefix | 19,182 | No red 3-term progression |
| Positive 17-tuples in the prefix | 2,278 | No blue 17-term progression |
| Negative pairs | 139 | For every `d = 1,…,139`, at least one of cells `278−2d` and `278−d` is blue |
| Negative unit clauses | 2 | Cells 277 and 276 are blue |
| Positive tail clause | 1 | Some cell in 261 through 275 is red |
| **Total** | **21,602** | **278 Boolean variables** |

The ordinary 279-cell avoidance formula gives an independent way to derive the endpoint clauses. Set cell 278 to red. Each 3-term progression ending at that cell becomes one of the 139 negative pairs. All 17 blue-avoidance clauses ending there are satisfied. The final two units and the red-tail clause impose H4's suffix conditions.

The first encoding omits the global bounds on the red count. A refutation of this encoding would suffice. The parent reduction proves the bounds independently from the same avoidance hypotheses. Sixteen disjoint intervals of seventeen cells each need a red cell. Each of 34 disjoint eight-cell blocks contains at most four reds, as does the remaining six-cell tail. Thus the two extra hypotheses do not shrink the set of valid prefixes.

The second encoding adds a balanced tree of binary adders for the red count. Truth-table clauses define each parity and carry output from its inputs. A clause forbids every total outside 16 through 140. The resulting formula has 1,378 variables and 29,045 clauses. `check_cardinality.py` unit-propagates the extra clauses on four orderings of the input cells and every possible red total.

## Measurements and limitations

The default 60-second run on the 21,602-clause encoding and the six-second trials on the last-red subcases 261, 262, 267, and 275 all returned UNKNOWN. The five-minute trial used the full exact counterexample encoding with both count bounds, the UNSAT-oriented preset and initially blue phase. The solver emitted no large proof file on the timed runs.

The separate 1,000-conflict run emitted the incomplete 332,002-byte ASCII LRAT file `sample.lrat`. Independent replay in `audit_prefix.py` checked all 1,015 RUP additions against 37,013 positive clause hints. No empty clause was derived. This sample gives a measurement of untrimmed trace output on that run. It does not bound the size of a possible final trimmed proof or demonstrate kernel compatibility.

## Constraint on local proofs

The 278-cell coloring in Ahmed's *Two New van der Waerden Numbers*, Table 1, has 40 red cells and satisfies every H4 hypothesis. Its full set of endpoint witness differences is 55, 69, 76 and 137. Therefore 54 cannot be a universal upper bound on the needed difference. [Source paper](https://math.colgate.edu/~integers/k32/k32.pdf)

A second test aligns Ahmed's red cell 273 with endpoint 278 and pads the first five cells with blue. This produces a 39-red prefix satisfying every clause except exactly five blue 17-term progressions. Their zero-based starts and differences are (3,9), (1,11), (0,17), (2,17), and (4,17). In particular the entire interval from 5 through 278 inclusive avoids both forbidden progressions. These two examples concern different colorings. Neither is a model of the full negated H4 formula.

## Reproduction

Run `python encode.py` for the primary formula, then `python derived.py` for the cardinality and last-red variants. `python check_cardinality.py`, `python witness.py`, and `python audit_prefix.py` reproduce the discrete checks. `manifest.json` records exact CaDiCaL arguments, elapsed times, conflict counts, file hashes, and the solver executable hash. The solver bundled with Lean 4.33.1 reports version 2.1.2. The time limits describe these trials.
