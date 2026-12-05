# Full-state-period incidence peeling through one million

## Unbounded obstruction for an irredundant prime-residue cover

Fix input parity, a residue for every odd covering prime, and the corresponding admissible Fibonacci index pairs. Let T_p be the exact return period of the Fibonacci state modulo p. If a prime cover is inclusion-minimal, then for every prime q and integer j>v_q(6), writing
`G = {p : v_q(T_p) >= j}`,
every nonempty G must satisfy
`sum_{p in G} 2 / q^(v_q(T_p)-j+1) >= 1`.

Proof: if a pair (s0,t0) survives the outside primes, take L to be a common multiple of 6 and their full-state periods, with v_q(L)<=j-1 (the lcm suffices). Keep t=t0 and vary s=s0+Lx. The parity and outside residues stay fixed. Modulo p, the distinct-state orbit length is r_p=T_p/gcd(T_p,L), hence r_p is a multiple of q^(v_q(T_p)-j+1). At fixed parity the Fibonacci coordinate hits any specified value at most twice in a distinct-state orbit: the already checked lemma A154258.Lifting.fiber_card_le_two is exactly this bound. One can also derive it from Cassini, since a prescribed first coordinate fixes at most two successors. Uniform x over a common multiple of the r_p yields forbidden density at most 2/r_p. If the displayed sum is strictly less than 1, some x survives every prime in G. Thus a cover would already be a cover after removing G, contradicting inclusion-minimality. Index lower bounds are preserved by choosing nonnegative x.

Consequences, with no bound on the prime sizes:
- For q>=5 dividing any state period in an irredundant k-prime cover, at least ceil(q/2) covering primes have q dividing their periods. In particular q<=2k. (For q=2,3 the analogous conditions start above their valuation in 6.)
- A group can be peeled even if it contains several primes and the largest period factor is shared. Repeated powers give a stronger weighted inequality than just the number of incidences.
- In a finite universe, a valid deletion sequence proves that every cover with support contained in that universe restricts to a cover on the final surviving support. In particular NO inclusion-minimal cover inside the universe uses any of the deleted primes. This structural conclusion is independent of whether the core has been proved cover-free. If the core is already cover-free, any cover must also include at least one surviving non-core prime.

## Exact computation

The generator computes a candidate period dividing p-1 or 2(p+1) (p=5 separately), reduces by its prime divisors, and checks both return and minimality by modular fast doubling. It enumerates all prime-power incidence groups whose threshold exceeds the core valuations. The verifier reconstructs the groups from the active support and independently checks the rational bound by clearing denominators. Each group is removed only with a strict inequality.

| Universe of odd primes | Protected core | Deleted | Groups | Non-core survivors | Max deleted-group bound |
|---|---:|---:|---:|---:|---:|
| <=100000 | 341 (<=2300) | 4658 | 1799 | 4592 | 24/29 |
| <=1000000 | 341 (<=2300) | 51354 | 12949 | 26802 | 384/401 |

For the million-prime bound, all 78,497 odd primes were enumerated. The 51,354 deleted primes include 999979; any inclusion-minimal cover confined to this universe is supported on at most 27,143 specified primes. Because the existing 2300 core exclusion is both-parity, any cover inside the universe must use at least one of the 26,802 surviving non-core primes. The step can have arbitrary prime powers. This is not a contiguous exclusion up to one million; in particular a cover with a prime exceeding the universe cutoff is not constrained by the finite deletion list.

The independent C++ audit reconstructed Q^T using modular 2x2 matrix exponentiation, trial-divided T independently, verified nonreturn at T/q for each prime divisor q, and enumerated all primes by a separate sieve. It accepted all 78,497 exact periods, with no missing or extra rows.

## Reproduction

```sh
python3 period_incidence.py --limit 100000 --core 2300 --out incidence-100000.json
python3 period_incidence.py --limit 1000000 --core 2300 --out incidence-1000000.json
python3 period_incidence.py --out incidence-1000000.json --verify
python3 - <<'PY' > periods-1000000.tsv
from math import prod
from period_incidence import period_data
for p,f in period_data(1000000).items():
    print(p,prod(q**e for q,e in f.items()))
PY
g++ -O3 -std=c++17 audit_periods.cpp -o audit_periods
./audit_periods 1000000 < periods-1000000.tsv
```

Generated artifacts (exact byte SHA-256):
- incidence-100000.json: 300b39aa095a199d3d6a2c87bd346d33faec48cc857b98e45d99d557099fe495
- incidence-1000000.json: bf53df405fba58790ff6adbe46cc86c1a7c2b5f3f73314d0e4a18c1e2e0a6223
- periods-1000000.tsv: adf60b9947a2f069e0c04a21eb9e9e84b94a673f42d7a0c38664d537d335fc61

Locally tested source digests:
- period_incidence.py: e3bd428f6e961f7b3fbd071b8921a3bab01c5cef4f0df73a0949f31733300ab9 (git blob f6e6f6ce13cf2a4eca5449742773de0022c6619d).
- audit_periods.cpp: a9d8319471dbff905d267cacd5fb03c2d65d68df2b95b519b06060811b164aff (git blob 901a6a903a9cf960a170b45b54e14e4856725235).

The finite group argument uses a kernel-checked fiber theorem, but the incidence sequence and its number-theoretic connection are computational and mathematical results, not a complete new kernel theorem. No pointwise representation or counterexample is claimed. The root remains open.
