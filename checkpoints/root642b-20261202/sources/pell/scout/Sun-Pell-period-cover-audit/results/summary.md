# Period-cover results

Completed December 2, 2026, UTC.

The exact capacity search excluded complete covers for both parities at 23 of the 24 directly tested common periods. The five maximal successful exclusions under divisibility are 480, 720, 1008, 1680, 2520. A cover with period dividing one of these numbers would remain a cover when its grid was repeated to the larger period. Consequently the exclusions apply to 51 distinct even periods.

The directly excluded periods were 12, 24, 36, 48, 60, 72, 90, 96, 120, 144, 180, 240, 252, 360, 420, 480, 504, 720, 840, 1008, 1260, 1680, 2520.

For periods 12 and 24 the independent full-grid program tried every choice of one residue for every eligible odd prime. The best systems for period 12 both leave 40 of 72 cells uncovered. At period 24 the best systems leave 84 of 288 cells uncovered for even integers and 91 of 288 for odd integers. These counts include all grid cells, including cells with equal integer shifts.

The largest runs used the first 92 indices, trial division through ten million, a two-million-node cap, and a nominal 150-second cap checked every 256 nodes. The following table records distinct sample shifts and actual elapsed times.

| Period | Parity of $N$ | Sample shifts | Known primes | Capacity granted to unknown primes | Branch nodes | Seconds | Outcome |
|---:|---|---:|---:|---:|---:|---:|---|
| 1680 | Even | 4,187 | 44 | 19 | 13,300 | 14.608 | Complete cover excluded |
| 1680 | Odd | 4,186 | 44 | 19 | 2,257 | 7.135 | Complete cover excluded |
| 2520 | Even | 4,187 | 54 | 64 | 49,095 | 57.543 | Complete cover excluded |
| 2520 | Odd | 4,186 | 54 | 75 | 3,359 | 11.029 | Complete cover excluded |
| 5040 | Even | 4,187 | 70 | 112 | 47,104 | 150.319 | Time or node limit reached |
| 5040 | Odd | 4,186 | 70 | 123 | 75,520 | 150.269 | Time or node limit reached |

The uniformly weighted initial capacity bound often exceeds the size of the sample. The solver then conditions on the chosen residue of a prime and recomputes capacities on the still-uncovered rows. At period 2520 both parities exhaust the branches before the limit. The records retain the unfavorable capacity allowances given to unclassified factors of the period content.

The two main run files contain 48 records with 394.402 recorded aggregate seconds. The field `solution_on_sample` can include assignments that use the unknown-prime allowance. It supplies neither an assignment to those unidentified primes nor a cover of the entire grid.

`small-prime-periods.json` lists 61 primes below one billion gathered from the tested eligible sets. Each listed prime was trial-divided through its square root and each period was checked by returning to the recurrence state $(0,1)$. The list is a sample for subsequent finite searches.

Larger common periods, primes outside the tested families, and counterexamples without a complete periodic cover remain possible. The experiment supplies no explicit integer refuting the conjecture, universal proof, canonical acceptance or prize award.
