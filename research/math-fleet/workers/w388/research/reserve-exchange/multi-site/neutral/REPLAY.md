# Tight reserve permutations and 97 replayed transitions

The two explicit primorial covers establish \(Y(128257)\ge 837219\) and \(Y(128959)\ge 839037\). Both endpoints survive and every integer strictly between them is covered by a single specified residue per prime up to the cutoff.

| Last prime | Prime count | Starting gap | Final gap | Moves | Neutral permutations | Total incidences | Covered exactly once |
|---|---:|---:|---:|---:|---:|---:|---:|
| 128257 | 12007 | 836730 | 837220 | 47 | 13 | 2283788 | 208850 |
| 128959 | 12070 | 838382 | 839038 | 50 | 15 | 2289159 | 209270 |

A neutral move permutes some rows that each covered a single private site. Reassigning the rows to the same set of sites changes which exterior positions and shared sites are covered. Later moves exploit the new private sites to extend one or both ends. The register stores every edited prime and new residue in the coordinates before translation. After each move subtract the new left endpoint from every residue modulo its prime.

Run `python3 verify.py` from any directory. It regenerates the primes, reconstructs the entire sequence beginning with the two parent vectors, marks every congruent location after every edit, checks exact endpoint survival and finally compares every residue. Its checks also apply to the two final vectors alone through the function `tally`. The maximum incidence multiplicity is 13 in both final covers. Their extremality is open. The earlier stock Lean jobs refer to the named parent vectors.
