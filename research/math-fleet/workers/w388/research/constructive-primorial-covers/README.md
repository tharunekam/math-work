# Explicit residue covers for the canonical primorial function

For each row, the supplied assignment chooses one congruence class for every prime through the cutoff. It covers every integer from 1 through the verified width and spares both neighboring integers. The Chinese remainder theorem translates this assignment into an actual gap between consecutive units modulo the primorial. In the notation of the registered problem this proves the lower bounds for `Erdos687.Y` below.

| Number of primes | Last prime | Verified width | Gap between units | Weeks Table 3 fixed-base gap | Classical comparison quoted there |
|---:|---:|---:|---:|---:|---:|
| 300 | 1,987 | 7,799 | 7,800 | 3,970 | 3,958 |
| 400 | 2,741 | 11,407 | 11,408 | 5,316 | 5,462 |
| 500 | 3,571 | 15,299 | 15,300 | 6,694 | 7,118 |
| 1,070 | 8,597 | 42,007 | 42,008 | 15,212 | 17,162 |
| 10,070 | 105,533 | 725,075 | 725,076 | 169,420 | 211,058 |

The residue data contain five independent assignments. To check them directly, run

```sh
python3 -I verify_residues.py canonical-residues.json
```

The verifier regenerates the primes by trial division. For each listed class it marks the corresponding ordinary integer progression, assigns a prime to each covered site, and checks the congruence once more for every site. It hashes the sequence of first covering primes and checks that 0 and the specified gap are uncovered. This check uses only the Python standard library. The combined residue file has SHA-256 `3956129453f9eba02fdfda53fbad33714cb56dae3947cb7a793db7affd95e3c8`.

To regenerate a row, run `node generate_residues.cjs PRIME_COUNT EVEN_TARGET SEED` using the fields of that row. For example, the largest uses `10070 725000 37`. The algorithm works on the positive even sites of the requested interval, while the prime 2 covers the odd sites. It processes the remaining primes in increasing order, choosing a class that covers the most remaining sites and breaking ties with the recorded deterministic seed. When there are enough unassigned primes for the residual sites, it assigns one distinct prime per site. Finally it extends the covered interval left and right through already covered sites and translates the resulting classes. The largest assignment adds 62 sites on the left and 14 on the right. Its three command arguments reproduce the same residue vector.

The finite computations started with a check of Alben Weeks's October 2026 release and its three published witnesses at indices 100, 150 and 200. The five assignments given here start with an empty odd-prime prefix and use their own computed residues. We compare them with the explicit Table 3 entries, without asserting maximality or priority over every other construction. Weeks credits the classical prime-residue completion approach and its historical antecedents in Section 7.2.5. The November sequel records separate Lean 4.19.0 verifications at other indices. Neither source establishes the asymptotic order asked by Erdős 687(i).

- Alben Weeks, *Computing Jacobsthal’s Function on Primorials: Exact Values and Constructive Bounds*, Table 3 and Section 7.2.5. https://hexagonmath.org/2610.00660v1
- Original release v1.0-paper, archive SHA-256 ce6793e56c70e5037109fe3b6341364ab9b539eabe152ed640dbc54296cdd848. https://github.com/albenweeks/JacobsthalFunction/releases/tag/v1.0-paper
- Alben Weeks, *Explicit Polynomial Bounds for Jacobsthal’s Function*, Section 4. https://hexagonmath.org/2611.01459v1
- Registered definition and normalization. https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/687.lean

The independent Python verifier checked all five complete residue vectors. A second reviewer regenerated the 10,070 primes independently, formed the union of the stated progressions in a byte array and found precisely two uncovered sites in [0,725076], at 0 and 725076.

## Lean verification of the 7,799-site interval

The included Lean 4.33.1 proofs establish that each of 7,799 consecutive integers at a specified CRT translate has a divisor between 2 and 1,987. A separate row assignment can also be read directly as the witness in the definition of the covering function. The native replay of the translated interval took 139.203 seconds, exited with status zero, reported zero diagnostics and used only `propext`, `Classical.choice` and `Quot.sound`.

From this directory, with the registered Lean 4.33.1 release on PATH, run:

```sh
python3 -I lean/generate_lean.py canonical-residues.json 300 /tmp/Numerical300.lean
cmp lean/Numerical300.lean /tmp/Numerical300.lean
python3 -I lean/replay.py
```

The direct native proof check includes the two generic aggregation lemmas and `W388Numerical300.small_divisors`. The complete emitted diagnostics and command are preserved under `lean/`. The Linux release archive SHA-256 is `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.

The separate Windows original-import check targets the exact statement `7799 ≤ Erdos687.Y 1987` against FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Its source and workflow are pinned at https://github.com/tharunekam/math-work/commit/99f7c0466c5fb8d9ae82f4c5cebdb2faf47cb5f5 and its live check is at https://github.com/tharunekam/math-work/actions/runs/47791975738.

Erdős 687(i) asks for an asymptotic order as the cutoff tends to infinity. This research packet establishes five explicit finite lower bounds.
