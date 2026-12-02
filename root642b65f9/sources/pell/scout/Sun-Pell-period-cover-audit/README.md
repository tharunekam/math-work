# Covering congruences for Sun’s prime–Pell conjecture

This checkpoint concerns Zhi-Wei Sun’s conjecture that every integer $n>5$ equals $p+P_s+2P_t$ for an odd prime $p$ and positive Pell indices $s,t$. It tests whether a finite set of congruences on $n$ could prove the existence of counterexamples. A complete congruence cover would yield infinitely many failures even when zero Pell indices are allowed. The completed runs produced no such cover or individual counterexample. [Sun, Conjecture 1.7 and Remark 1.8](https://arxiv.org/pdf/0901.3075) · [Sun’s OEIS record](https://oeis.org/A154536/internal)

`model.md` proves the formula for all eligible prime moduli at a chosen common state period, the CRT implication, the treatment of differences equal to a filtering prime, and the branch capacity bounds. It also gives a field-theoretic bound on lifting an uncovered pair to a larger period. `results/summary.md` distinguishes rigorous capacity exclusions, incomplete searches, and fits on a sample. The last two outcomes leave the full covering question undecided. The underlying claims concern only this construction. They do not resolve the prize conjecture.

`period_cover.py` implements finite branch-and-bound with exact integer pruning. The solver may use SymPy to propose factors. It checks divisibility and uses Pocklington’s criterion before relying on a proposed primality result. For small primes the sieve gives an elementary certificate. Optional `dual_capacity.py` uses SciPy to propose row weights, then verifies the resulting inequality with integer arithmetic. A missing dual witness leaves a search branch open. The recorded demonstration uses the unweighted integer bounds throughout.

The `results` directory contains newline-delimited JSON records of the frozen-code runs. A resource-limit status can vary with machine load. Each row records the period, parity, number of sample points, remaining cofactor, unknown-prime capacity, exact branch count, terminal counts, and elapsed wall time. `runner.sh` reproduces the chosen experiment settings. The necessary-condition solver samples actual Pell sums at the requested number of initial indices. A successful test on this sample would require a subsequent explicit all-residues verification before it could supply an actual cover.

`search-audit.md` audits the companion scalar scanner. `replay_candidate.py` checks its certificate files independently, using matrix exponentiation to reconstruct each Pell term. The files in `controls/` test the mechanics. The 2176 record uses coefficient one and is already known. The record at six uses the prize coefficient and contains prime differences, as required by the conjecture. Neither control is a new prize witness.

The recorded environment used Python 3.12.16 and SymPy 1.14.0. The optional LP extension used NumPy 2.3.5 and SciPy 1.17.0. From the unpacked directory a minimal verification is

```sh
python replay_candidate.py controls/control-known-multiplier1.json controls/control-representable-six.json
python period_cover.py --periods 12 24 48 120 --sample 36 --output quick.jsonl
```
