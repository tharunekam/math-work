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

The numerical certificates have two arithmetic implementations. A native Lean replay of the concrete large intervals is a separate outstanding gate. The printed answer at the original prize target remains open.
