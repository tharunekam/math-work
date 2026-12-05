# Direct proof experiments for W135

W135 fixes seven orientations of ordered triples among 16 points. The direct finite certificate already replays through an empty clause. Its complete Lean source occupies 2,344,061 bytes, above the upstream limit of 524,288 bytes. That candidate uses 10,754 geometric premises, 15,848 learned clauses and 487,740 hint references. Its SHA-256 digest is `d3cc7d83f428a928db3d4666dd5e34ac1a9fe366d96e5ef32f8801f59618970d`.

The four-case bundle adds the orientations of triples `(11,12,13)` and `(2,4,6)`. Its four independently replayed files occupy 486,507, 460,822, 450,421 and 441,572 bytes. The worker manifest records their individual hashes, exact inputs and certificate sizes. [Selected sources and evidence](../../official/inputs.json)

## Geometric encodings and measured search cost

The direct instance has 35,751 clauses. Matched baseline runs returned UNSAT after 16,131 and 16,634 conflicts using clause-order seeds 1 and 14. All 46 completed runs represented below returned the solver's UNSAT exit code 20. Conflict counts depend on the encoding and ordering. The proof-size comparison uses measured full sources.

| Encoding or experiment family | Completed runs | Solver conflicts |
|---|---:|---:|
| Baseline, five-point existence, endpoint fan and subchain implications | 8 | 16,078–17,541 |
| Seven-point and eleven-point cups-and-caps bounds on subsets | 6 | 15,135–17,476 |
| Longest cup and cap ending or starting at each ordered pair | 4 | 17,000–20,007 |
| Replace explicit forbidden long chains with those left and right ranks | 4 | 18,065–22,417 |
| Replace eight packet constraints by an equivalent four-clause basis on each quadruple | 10 | 15,307–20,129 |
| Unit and binary consequences found by probing every signed literal | 6 | 16,154–17,475 |
| Short clauses derived from the four separate case proofs | 8 | 15,055–19,238 |

The four-clause basis reduces the initial CNF to 28,471 rows. Exhaustion of the sixteen four-bit patterns verifies that either of two bases defines the same eight monotone packets. The left and right ranks use the fact that two monochromatic chains sharing their terminal and initial ordered pair concatenate to a chain of length `k + l - 2`. The variants with witness variables explicitly represent the preceding or following vertex that attains a rank. The two-sided bounds increased solver conflicts in these runs.

Four further direct runs produced complete positive-hint LRAT derivations with different CaDiCaL configurations. After trimming, those derivations retained 22,485 to 26,123 learned clauses and 628,896 to 709,213 hints. Earlier time-limited trials returning UNKNOWN cannot be counted as successful shorter proofs.

Among these encodings the lowest observed direct conflict count was 15,055. The measurements give no practical direct replacement that fits the size limit. A different geometric argument or proof representation could change that outcome. [Complete measurements](measurements.json)
