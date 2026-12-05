# Higher pure Sadowski sections

Let P be the square-producing point at 0 and Q the point at 4t+1. For all signed combinations mP+nQ of the prescribed size, modulo simultaneous reversal of signs, test each of the four rational two-torsion translations. The companion generator has coefficient zero in this search. The preceding pure-lattice packet covers sizes 3 through 6 and supplies exact generic group arithmetic and the Pell seed-reduction proof.

For each rational abscissa N/D, polynomial division gives A+R/D. After multiplying by the fixed common denominator of the coefficients of A, a nonzero proper rational remainder has magnitude below one at all sufficiently large t. The coarse coefficient bound in pure-lattice/shell.py makes that threshold explicit and excludes poles and zeros of the remainder beyond it. Enumerate every positive solution of s²=33t²+46t+17 through the individual threshold, and directly test the denominator and any integral value. A zero remainder is preserved as a polynomial exception and must be handled on its own. The current result applies to positive Pell parameters only.

The completed first extension has 68 vectors of sizes 7 through 10 and 272 distinct translated abscissas. All are nonpolynomial. The 2,000 exceptional chart-parameter cases yielded no poles or integral values. verify.py independently recomputes ordinary point addition in the monic coordinate u=(12t+7)(12t²+19t+8)x on every one of those cases. The complete compressed table includes the rational-function hash, individual bound and candidate counts.

```sh
python3 scan.py 7 10
python3 verify.py shell-7-10.jsonl
```
