# Finite certificates for the 65537 case

These certificates cover the two arithmetic ranges left after reducing to e ≥ 16 and excluding a = 48. Write z = 65537 and ρ(P) = ∏(p+1)/∏p for an increasing prefix P of the simple odd primes. The lower endpoint used in each search is 2/((1+2^(−a_min))(1+z^(−16))). The strict upper endpoint is 2/(1+2^(−16)) when a = 16, and 2 when a ≥ 80.

| Range | Prefixes | Distinct composites witnessed | Largest cutoff | Largest row count |
| --- | ---: | ---: | ---: | ---: |
| a = 16, using v₂(∏(p+1)) ≤ 16 | 183 | 104 | 12,069 | 2 |
| a = 16, using only the abundance window | 713 | 604 | 1,352,373,620,642 | 3 |
| a ≥ 80 | 10,351 | 4,367 | 383,998,144,601,543,103,723,016 | 5 |

For a cutoff M and k ≥ 2 satisfying 2M ≤ z^k, the adaptive forest bound uses loss 2r+4k+4, where r is the number of prefix primes unused as children. A tail closes if M exceeds loss and ρ(P)·M/(M−loss) is strictly below the lower endpoint. For each cutoff the generator enumerates all next values x with low < x ≤ M, x ≠ z, and x+1 = 2^b z^j d, where b ≥ 1, j ≥ 0, and d ranges over products of subsets of unused primes. It retains a branch or supplies a checked proper divisor. A probable-prime test helps generate the data.

The independent verifier enumerates the subset products from the chosen prime sequence, rechecks every interval, open branch and terminal inequality, and verifies every proper divisor. It uses Python's arbitrary-precision integers and needs no primality test or third-party package. The optional budget is recorded by the certificate's `check_budget` field.

```sh
python audit_certificate.py certificate_a16.json certificate_a16_no_budget.json certificate_a80.json
```

Regenerating the trees requires Python 3 and SymPy. The separate horizon survey also supports changing both exponent caps.

```sh
python build_certificate.py
python horizon_search.py 80 0 16 0 0 0
```

`WitnessTable.lean` supplies potential divisors to the Lean checker for all three trees. For a candidate x it retrieves the list at x modulo 509. The 509 lists contain at most nine factors each. Divisibility and the strict proper-factor bounds must be checked by the consumer. To reproduce the table and check each of the 4,409 distinct composite inputs in Lean 4.33.1, run the following from this directory with the pinned Lean executable on PATH.

```sh
python make_witness_table.py --kernel-audit
lean -o WitnessTable.olean WitnessTable.lean
LEAN_PATH=. lean -j1 -DElab.async=false WitnessAudit.lean
```

The increasing-prefix strategy and candidate form come from the `proofs/verify-thmC` program in Mason Hargrave's archive. This implementation uses fixed rational endpoints, adaptive integer cutoffs, and explicit proper-divisor witnesses. [Source archive](https://doi.org/10.5281/zenodo.24713536)
